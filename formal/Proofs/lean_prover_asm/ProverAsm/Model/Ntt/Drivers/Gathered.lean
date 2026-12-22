module

public import ProverAsm.Model.Ntt.Drivers.Run
public import Mathlib.Data.List.Nodup

/-!
# The gathered pass

`GatheredPass` (`crates/prover/pcs/src/ntt/gathered.rs`) runs the layers `layer, …, layer + g - 1`
in one sweep of the buffer: for each residue `r < step = 2^(log_d-layer-g)`, each layer-`layer`
block `b` the buffer holds, the group of rows `b·2^(log_d-layer) + r + i·step` (`i < 2^g`) is
gathered into scratch, transformed there by `run_layers` (the group is block `b` of a domain of
`2^(layer+g)` rows split at layer `layer`) and written back (`transform_and_drain`).

The buffer is the model's `Buf` in the domain's rows: the window holds rows
`first_row, …, first_row + held - 1`, and `Window::row` subtracts `first_row`. The thread's scratch
is the second component of the state: its words on entry to the pass are a parameter, and no
result depends on them.

The source (`Source`): the buffer's own blocks (`replicas`), copies of the buffer's first block
(`inPlace`), copies of a row-major message held apart (`rows`), or copies of a lane-major message
(`lanes`) that the pass transposes through a stage, 8 residues and 8 lanes at a time
(`Stage::fill`). A source other than `replicas` is read once per residue, before any block is
written, and the first block is written last.

`parallel::for_each_chunk(n, f)` is modelled under the pool's contract: `f(lo, hi)` on the chunks
`[lo, hi)` of a partition of `0, …, n - 1`, in order (`forEachChunk`, `IsChunking`); the chunks are
the pool's choice, and the results hold for every partition. Disjointness obligation of the site:
the task of residue `r` (of the octet of lanes and the batch of residues, for `lanes`) reads and
writes only the rows of that residue (and those lanes), `foldl_disjoint`'s `S`.

`gatheredPass_eq`: the pass leaves each row the window holds as the layers on the source's
replicas.
-/

@[expose] public section

namespace ProverAsm.Model.Ntt

open LeanVM.Parameters LeanVM.Prover

/-! ## The pool's chunks -/

/-- A partition of the tasks `0, …, n - 1` into chunks `[lo, hi)`, in order. -/
def IsChunking (n : Nat) (cs : List (Nat × Nat)) : Prop :=
  cs.flatMap (fun c ↦ List.range' c.1 (c.2 - c.1)) = List.range n

/-- `parallel::for_each_chunk` under the pool's contract: `body lo hi` on each chunk, in order. -/
def forEachChunk {σ : Type} (cs : List (Nat × Nat)) (body : Nat → Nat → σ → σ) (s : σ) : σ :=
  cs.foldl (fun s c ↦ body c.1 c.2 s) s

/-- A closure that runs its chunk's tasks one by one runs every task, in order. -/
theorem forEachChunk_eq {σ : Type} (n : Nat) (cs : List (Nat × Nat)) (h : IsChunking n cs)
    (task : Nat → σ → σ) (s : σ) :
    forEachChunk cs (fun lo hi s ↦ (List.range' lo (hi - lo)).foldl (fun s t ↦ task t s) s) s =
      (List.range n).foldl (fun s t ↦ task t s) s := by
  rw [← h, List.foldl_flatMap]; rfl

/-! ## The source -/

/-- Where the layer-`start` blocks of a transform come from (`Source`). -/
inductive Source where
  /-- The buffer holds them. -/
  | replicas
  /-- Each is a copy of the buffer's first block. -/
  | inPlace
  /-- Each is a copy of this row-major message. -/
  | rows (msg : Buf)
  /-- Each is this lane-major message of `nLanes` lane blocks, transposed. -/
  | lanes (msg : Array K) (nLanes : Nat)

/-- Word `t` of row `j` of a lane-major message of `nLanes` lane blocks of `rows` words, in a row of
`numNtts` words: word `j` of lane block `numNtts - 1 - t`, zero in the leading padding
(`transpose_lane_major`, `Stage::fill`). -/
def laneWord (msg : Array K) (nLanes rows numNtts j t : Nat) : K :=
  if t < numNtts - nLanes then 0 else msg.getD ((numNtts - 1 - t) * rows + j) 0

/-- The buffer of replicas a source stands for, blocks of `B` rows, the window from `firstRow`. -/
def Source.buf (src : Source) (B firstRow numNtts : Nat) (f : Buf) : Buf :=
  match src with
  | .replicas => f
  | .inPlace => fun p l ↦ f (firstRow + p % B) l
  | .rows m => fun p l ↦ m (p % B) l
  | .lanes msg n => fun p l ↦ laneWord msg n B numNtts (p % B) l

/-! ## The pass -/

/-- The geometry of a gathered pass (`GatheredPass::new`): layers `layer, …, layer + g - 1` of a
domain of `2^D` rows, `numNtts` words a row, the window's rows from `firstRow`, `held` of them. -/
structure Gathered where
  D : Nat
  layer : Nat
  g : Nat
  numNtts : Nat
  firstRow : Nat
  held : Nat

namespace Gathered

/-- `block_rows`. -/
def B (gp : Gathered) : Nat := 2 ^ (gp.D - gp.layer)

/-- `log_step`. -/
def logStep (gp : Gathered) : Nat := gp.D - gp.layer - gp.g

/-- `step`. -/
def step (gp : Gathered) : Nat := 2 ^ gp.logStep

/-- `first_block`. -/
def firstBlock (gp : Gathered) : Nat := gp.firstRow / gp.B

/-- The blocks the window holds, in the order a task visits them (`blocks.rev()`). -/
def blocks (gp : Gathered) : List Nat := (List.range (gp.held / gp.B)).reverse.map (gp.firstBlock + ·)

/-- A group's `run_layers`: block `b` of a domain of `2^(layer+g)` rows split at layer `layer`. -/
def runGroup (t : AdditiveNtt) (gp : Gathered) (buf : Buf) (src : Option Buf) (b : Nat) : Buf :=
  runLayersSub t buf src (gp.layer + gp.g) gp.layer gp.layer b none

end Gathered

/-- `gather`: rows `first + i·step` of `f`, as the rows `i` of a buffer of their own. -/
def gather (f : Buf) (first step : Nat) : Buf := fun i l ↦ f (first + i * step) l

/-- `transform_and_drain`'s write-back of the group at residue `r` of block `b` (blocks of `B`
rows, the group's rows `step` apart): group row `i` to row `b·B + r + i·step`. -/
def drain (f : Buf) (B b step r : Nat) (out : Buf) : Buf := fun p l ↦
  if p / B = b ∧ p % step = r then out (p % B / step) l else f p l

/-- The write-back of a staged group, the batch `tb` of residues and the octet `o` of lanes:
lane `8s + k` of group row `i` to lane `8o + k` of row `b·B + 8tb + s + i·step`. -/
def drainLanes (f : Buf) (B b step tb o : Nat) (out : Buf) : Buf := fun p l ↦
  if p / B = b ∧ p % step / 8 = tb ∧ l / 8 = o then out (p % B / step) (p % step % 8 * 8 + l % 8)
  else f p l

/-- `message_rows`: the group a message source gives residue `r`, gathered into the stage once per
residue; `none` for replicas, whose blocks gather their own rows. -/
def messageRows (gp : Gathered) (src : Source) (f : Buf) (r : Nat) : Option Buf :=
  match src with
  | .rows m => some (gather m (gp.firstBlock * gp.B + r - gp.firstRow) gp.step)
  | .inPlace => some (gather f (gp.firstBlock * gp.B + r) gp.step)
  | _ => none

/-- One block of a task, the state `(buffer, scratch)`: with a stage, the first block transforms
the stage in place and the others a copy of it in scratch; without, the block's own rows are
gathered into scratch. -/
def blockStep (t : AdditiveNtt) (gp : Gathered) (stage : Option Buf) (r b : Nat) (st : Buf × Buf) :
    Buf × Buf :=
  match stage with
  | some stage =>
    if b = gp.firstBlock then (drain st.1 gp.B b gp.step r (gp.runGroup t stage none b), st.2)
    else
      let out := gp.runGroup t st.2 (some stage) b
      (drain st.1 gp.B b gp.step r out, out)
  | none =>
    let out := gp.runGroup t (gather st.1 (b * gp.B + r) gp.step) none b
    (drain st.1 gp.B b gp.step r out, out)

/-- The task of residue `r`, over every block the window holds. -/
def gatheredTask (t : AdditiveNtt) (gp : Gathered) (src : Source) (r : Nat) (st : Buf × Buf) :
    Buf × Buf :=
  let stage := messageRows gp src st.1 r
  gp.blocks.foldl (fun st b ↦ blockStep t gp stage r b st) st

/-- `Stage::fill`: the octet `o` of lanes of the batch `tb` of residues, lane `8s + k` of row `i`
being lane `8o + k` of message row `8tb + s + i·step`. -/
def stageFill (gp : Gathered) (msg : Array K) (nLanes tb o : Nat) : Buf := fun i j ↦
  laneWord msg nLanes gp.B gp.numNtts (8 * tb + j / 8 % 8 + i * gp.step) (8 * o + j % 8)

/-- One block of a staged task. -/
def stagedBlockStep (t : AdditiveNtt) (gp : Gathered) (stage : Buf) (tb o b : Nat) (st : Buf × Buf) :
    Buf × Buf :=
  if b = gp.firstBlock then (drainLanes st.1 gp.B b gp.step tb o (gp.runGroup t stage none b), st.2)
  else
    let out := gp.runGroup t st.2 (some stage) b
    (drainLanes st.1 gp.B b gp.step tb o out, out)

/-- The task of the octet `o` of lanes and the batch `tb` of residues, of a lane-major message. -/
def stagedTask (t : AdditiveNtt) (gp : Gathered) (msg : Array K) (nLanes o tb : Nat) (st : Buf × Buf) :
    Buf × Buf :=
  let stage := stageFill gp msg nLanes tb o
  gp.blocks.foldl (fun st b ↦ stagedBlockStep t gp stage tb o b st) st

/-- `GatheredPass::run` over the chunks `cs` of the residues (batches of residues, for `lanes`). -/
def gatheredPass (t : AdditiveNtt) (gp : Gathered) (src : Source) (cs : List (Nat × Nat))
    (st : Buf × Buf) : Buf × Buf :=
  match src with
  | .lanes msg n =>
    forEachChunk cs (fun lo hi st ↦ (List.range (gp.numNtts / 8)).foldl (fun st o ↦
      (List.range' lo (hi - lo)).foldl (fun st tb ↦ stagedTask t gp msg n o tb st) st) st) st
  | src => forEachChunk cs (fun lo hi st ↦
      (List.range' lo (hi - lo)).foldl (fun st r ↦ gatheredTask t gp src r st) st) st

/-- The tasks of `gatheredPass`: the residues, or the batches of residues of a lane-major message. -/
def Source.tasks (src : Source) (step : Nat) : Nat :=
  match src with
  | .lanes .. => step / 8
  | _ => step

/-! ## The pass is the layers -/

namespace Gathered

/-- The window of a pass: whole blocks. -/
structure Ok (gp : Gathered) : Prop where
  layer_g : gp.layer + gp.g ≤ gp.D
  first : gp.B ∣ gp.firstRow
  held : gp.B ∣ gp.held

variable {gp : Gathered}

theorem B_eq (gp : Gathered) (h : gp.layer + gp.g ≤ gp.D) : gp.B = 2 ^ gp.g * gp.step := by
  rw [B, step, logStep, ← Nat.pow_add]; congr 1; omega

theorem step_pos (gp : Gathered) : 0 < gp.step := pow_pos' _

/-- A row of block `b` at residue `r` is row `p % B / step` of its group. -/
theorem row_decomp (gp : Gathered) (h : gp.layer + gp.g ≤ gp.D) (p : Nat) :
    p = p / gp.B * gp.B + p % gp.step + p % gp.B / gp.step * gp.step ∧ p % gp.B / gp.step < 2 ^ gp.g := by
  have hB := gp.B_eq h
  have hs := gp.step_pos
  have h1 : p % gp.step = p % gp.B % gp.step := by
    rw [Nat.mod_mod_of_dvd _ (by rw [hB]; exact Dvd.intro_left _ rfl)]
  have h2 := Nat.div_add_mod' (p % gp.B) gp.step
  have h3 := Nat.div_add_mod' p gp.B
  refine ⟨by omega, ?_⟩
  apply Nat.div_lt_of_lt_mul
  rw [Nat.mul_comm, ← hB]; exact Nat.mod_lt _ (by rw [hB]; exact Nat.mul_pos (pow_pos' _) hs)

/-- Row `i` of the group at residue `r` of block `b`. -/
theorem group_row (gp : Gathered) (h : gp.layer + gp.g ≤ gp.D) (b r i : Nat) (hr : r < gp.step)
    (hi : i < 2 ^ gp.g) :
    (b * gp.B + r + i * gp.step) / gp.B = b ∧ (b * gp.B + r + i * gp.step) % gp.step = r ∧
      (b * gp.B + r + i * gp.step) % gp.B = r + i * gp.step ∧
      (b * gp.B + r + i * gp.step) % gp.B / gp.step = i := by
  have hB := gp.B_eq h
  have hlt : r + i * gp.step < gp.B := by
    rw [hB, Nat.add_comm]; exact mul_add_lt hi hr
  have d := div_mod_of_lt (a := b) hlt
  rw [Nat.add_assoc]
  refine ⟨d.1, ?_, d.2, ?_⟩
  · rw [show b * gp.B + (r + i * gp.step) = r + (b * 2 ^ gp.g + i) * gp.step by rw [hB]; ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · rw [d.2, Nat.add_mul_div_right _ _ gp.step_pos, Nat.div_eq_of_lt hr, Nat.zero_add]

/-- **A group's `run_layers` is the domain's layers on the group**, from an input that is the
group of `G`. -/
theorem runGroup_eq (gp : Gathered) (h : gp.layer + gp.g ≤ gp.D) (buf : Buf) (src : Option Buf)
    (b : Nat) (r σ : Nat → Nat) (hr : ∀ j, r j < gp.step) (G : Buf)
    (hin : ∀ i < 2 ^ gp.g, ∀ j, src.getD buf i j = G (b * gp.B + r j + i * gp.step) (σ j)) :
    ∀ i < 2 ^ gp.g, ∀ j, gp.runGroup (AdditiveNtt.standard gp.D) buf src b i j =
      layers (AdditiveNtt.standard gp.D).twiddle gp.D gp.layer gp.g G (b * gp.B + r j + i * gp.step) (σ j) := by
  intro i hi j
  have e := runLayersSub_view gp.D (gp.layer + gp.g) gp.layer gp.layer b gp.logStep r σ hr
    (by unfold logStep; omega) le_rfl (by omega) buf src G
    (fun i hi j ↦ by rw [show gp.layer + gp.g - gp.layer = gp.g by omega] at hi; exact hin i hi j)
    i (by rw [show gp.layer + gp.g - gp.layer = gp.g by omega]; exact hi) j
  rw [show gp.layer + gp.g - gp.layer = gp.g by omega] at e
  exact e

theorem mem_blocks (gp : Gathered) (b : Nat) :
    b ∈ gp.blocks ↔ gp.firstBlock ≤ b ∧ b < gp.firstBlock + gp.held / gp.B := by
  simp only [blocks, List.mem_map, List.mem_reverse, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro hb; exact ⟨b - gp.firstBlock, by omega, by omega⟩

theorem nodup_blocks (gp : Gathered) : gp.blocks.Nodup := by
  unfold blocks
  exact (List.nodup_reverse.2 List.nodup_range).map fun _ _ h ↦ by omega

/-- A row the window holds is in a block the window holds. -/
theorem mem_blocks_of (gp : Gathered) (hok : gp.Ok) (p : Nat) (h1 : gp.firstRow ≤ p)
    (h2 : p < gp.firstRow + gp.held) : p / gp.B ∈ gp.blocks := by
  rw [mem_blocks]
  obtain ⟨a, ha⟩ := hok.first
  obtain ⟨c, hc⟩ := hok.held
  have hB : 0 < gp.B := pow_pos' _
  have hf : gp.firstBlock = a := by rw [firstBlock, ha, Nat.mul_div_cancel_left _ hB]
  have hh : gp.held / gp.B = c := by rw [hc, Nat.mul_div_cancel_left _ hB]
  rw [hf, hh]
  rw [ha] at h1; rw [ha, hc] at h2
  constructor
  · exact (Nat.le_div_iff_mul_le hB).2 (by rw [Nat.mul_comm]; exact h1)
  · exact (Nat.div_lt_iff_lt_mul hB).2 (by rw [Nat.add_mul, Nat.mul_comm a, Nat.mul_comm c]; exact h2)

end Gathered

open Gathered

/-- The cells of block `b` at residue `r`. -/
def groupCells (gp : Gathered) (r b p : Nat) (_ : Nat) : Prop := p / gp.B = b ∧ p % gp.step = r

/-- A block's step leaves the cells outside its group. -/
theorem blockStep_out (t : AdditiveNtt) (gp : Gathered) (stage : Option Buf) (r b : Nat) (st : Buf × Buf)
    (p l : Nat) (hn : ¬ groupCells gp r b p l) : (blockStep t gp stage r b st).1 p l = st.1 p l := by
  unfold groupCells at hn
  unfold blockStep
  rcases stage with _ | stage
  · simp only [drain, hn, ↓reduceIte]
  · dsimp only
    split_ifs <;> simp only [drain, hn, ↓reduceIte]

/-- The value a group's write-back gives a cell of the group, from a `run_layers` whose input is
the group of `G`. -/
theorem drain_group (gp : Gathered) (h : gp.layer + gp.g ≤ gp.D) (f : Buf) (buf : Buf) (src : Option Buf)
    (r b : Nat) (hr : r < gp.step) (G : Buf)
    (hin : ∀ i < 2 ^ gp.g, ∀ l, src.getD buf i l = G (b * gp.B + r + i * gp.step) l) (p l : Nat)
    (hc : groupCells gp r b p l) :
    drain f gp.B b gp.step r (gp.runGroup (AdditiveNtt.standard gp.D) buf src b) p l =
      layers (AdditiveNtt.standard gp.D).twiddle gp.D gp.layer gp.g G p l := by
  unfold groupCells at hc
  obtain ⟨hd, hi⟩ := gp.row_decomp h p
  simp only [drain, hc, and_self, ↓reduceIte]
  rw [runGroup_eq gp h buf src b (fun _ ↦ r) id (fun _ ↦ hr) G hin _ hi l]
  rw [hc.1, hc.2] at hd
  simp only [id]
  rw [← hd]

/-- **A task leaves the cells outside its residue's groups.** -/
theorem gatheredTask_out (t : AdditiveNtt) (gp : Gathered) (src : Source) (r : Nat) (st : Buf × Buf)
    (p l : Nat) (hn : ¬ (p / gp.B ∈ gp.blocks ∧ p % gp.step = r)) :
    (gatheredTask t gp src r st).1 p l = st.1 p l :=
  foldl_out Prod.fst _ (groupCells gp r) (fun b s p l hn ↦ blockStep_out t gp _ r b s p l hn)
    gp.blocks st p l fun _ hb hc ↦ hn ⟨hc.1 ▸ hb, hc.2⟩

/-- **A task writes its residue's cells in the window with the layers on `G`**, from a state whose
cells there hold `G`'s, when its stage (if any) is the group of `G`. -/
theorem gatheredTask_in (gp : Gathered) (hok : gp.Ok) (src : Source) (r : Nat) (hr : r < gp.step)
    (st : Buf × Buf) (G : Buf)
    (hstage : ∀ stage, messageRows gp src st.1 r = some stage → ∀ b ∈ gp.blocks, ∀ i < 2 ^ gp.g, ∀ l,
      stage i l = G (b * gp.B + r + i * gp.step) l)
    (hown : messageRows gp src st.1 r = none → ∀ p l, p / gp.B ∈ gp.blocks → p % gp.step = r →
      st.1 p l = G p l) (p l : Nat) (hp : p / gp.B ∈ gp.blocks) (hpr : p % gp.step = r) :
    (gatheredTask (AdditiveNtt.standard gp.D) gp src r st).1 p l =
      layers (AdditiveNtt.standard gp.D).twiddle gp.D gp.layer gp.g G p l := by
  have h := hok.layer_g
  unfold gatheredTask
  generalize hst : messageRows gp src st.1 r = stage
  refine foldl_disjoint Prod.fst (fun b s ↦ blockStep (AdditiveNtt.standard gp.D) gp stage r b s)
    (groupCells gp r) st.1 (layers (AdditiveNtt.standard gp.D).twiddle gp.D gp.layer gp.g G)
    (fun a b p l ha hb ↦ by unfold groupCells at ha hb; omega)
    (fun b s p l hn ↦ blockStep_out _ gp stage r b s p l hn) gp.blocks
    (fun b hb s hs p l hc ↦ ?_) st gp.nodup_blocks (fun _ _ _ _ _ ↦ rfl) (p / gp.B) hp p l ⟨rfl, hpr⟩
  have hin : ∀ i < 2 ^ gp.g, ∀ l, (stage.getD (gather s.1 (b * gp.B + r) gp.step)) i l =
      G (b * gp.B + r + i * gp.step) l := by
    intro i hi l
    rcases stage with _ | stage
    · have hg := gp.group_row h b r i hr hi
      simp only [Option.getD_none, gather]
      rw [hs _ l ⟨hg.1, hg.2.1⟩, hown hst _ l (by rw [hg.1]; exact hb) hg.2.1]
    · exact hstage stage hst b hb i hi l
  unfold blockStep
  rcases stage with _ | stage
  · exact drain_group gp h s.1 _ none r b hr G hin p l hc
  · dsimp only
    split_ifs
    · exact drain_group gp h s.1 stage none r b hr G hin p l hc
    · exact drain_group gp h s.1 s.2 (some stage) r b hr G hin p l hc

/-! ## A lane-major message -/

/-- The cells of a staged group: block `b`, the batch `tb` of residues, the octet `o` of lanes. -/
def stagedCells (gp : Gathered) (o tb b p l : Nat) : Prop :=
  p / gp.B = b ∧ p % gp.step / 8 = tb ∧ l / 8 = o

theorem stagedBlockStep_out (t : AdditiveNtt) (gp : Gathered) (stage : Buf) (tb o b : Nat)
    (st : Buf × Buf) (p l : Nat) (hn : ¬ stagedCells gp o tb b p l) :
    (stagedBlockStep t gp stage tb o b st).1 p l = st.1 p l := by
  unfold stagedCells at hn
  unfold stagedBlockStep
  split_ifs <;> simp only [drainLanes, hn, ↓reduceIte]

/-- **A staged block's step writes its cells with the layers on the lane-major message.** -/
theorem stagedBlockStep_in (gp : Gathered) (h : gp.layer + gp.g ≤ gp.D) (h8 : 3 ≤ gp.logStep)
    (msg : Array K) (n tb o b : Nat) (htb : tb < gp.step / 8) (st : Buf × Buf) (f : Buf) (p l : Nat)
    (hc : stagedCells gp o tb b p l) :
    (stagedBlockStep (AdditiveNtt.standard gp.D) gp (stageFill gp msg n tb o) tb o b st).1 p l =
      layers (AdditiveNtt.standard gp.D).twiddle gp.D gp.layer gp.g
        ((Source.lanes msg n).buf gp.B gp.firstRow gp.numNtts f) p l := by
  have h8' : gp.step = 8 * (gp.step / 8) := by
    have : 2 ^ 3 ∣ gp.step := Nat.pow_dvd_pow 2 h8
    omega
  have hr : ∀ j, 8 * tb + j / 8 % 8 < gp.step := fun j ↦ by
    have := Nat.mod_lt (j / 8) (show 0 < 8 by omega); omega
  unfold stagedCells at hc
  obtain ⟨hd, hi⟩ := gp.row_decomp h p
  have run : ∀ buf src, src.getD buf = stageFill gp msg n tb o →
      drainLanes st.1 gp.B b gp.step tb o (gp.runGroup (AdditiveNtt.standard gp.D) buf src b) p l =
        layers (AdditiveNtt.standard gp.D).twiddle gp.D gp.layer gp.g
          ((Source.lanes msg n).buf gp.B gp.firstRow gp.numNtts f) p l := by
    intro buf src hs
    simp only [drainLanes, hc, and_self, ↓reduceIte]
    rw [runGroup_eq gp h buf src b (fun j ↦ 8 * tb + j / 8 % 8) (fun j ↦ 8 * o + j % 8) hr
      ((Source.lanes msg n).buf gp.B gp.firstRow gp.numNtts f) (fun i hi j ↦ by
        rw [hs]
        simp only [stageFill, Source.buf]
        rw [(gp.group_row h b _ i (hr j) hi).2.2.1]) _ hi _]
    have hl : (p % gp.step % 8 * 8 + l % 8) / 8 % 8 = p % gp.step % 8 := by
      have := Nat.mod_lt l (show 0 < 8 by omega)
      have := Nat.mod_lt (p % gp.step) (show 0 < 8 by omega)
      omega
    have hl' : (p % gp.step % 8 * 8 + l % 8) % 8 = l % 8 := by omega
    simp only [hl, hl']
    rw [show 8 * tb + p % gp.step % 8 = p % gp.step by omega, show 8 * o + l % 8 = l by omega,
      show b * gp.B + p % gp.step + p % gp.B / gp.step * gp.step = p by rw [← hc.1]; exact hd.symm]
  unfold stagedBlockStep
  split_ifs
  · exact run _ none rfl
  · exact run _ (some _) rfl

theorem stagedTask_out (t : AdditiveNtt) (gp : Gathered) (msg : Array K) (n o tb : Nat) (st : Buf × Buf)
    (p l : Nat) (hn : ¬ (p / gp.B ∈ gp.blocks ∧ p % gp.step / 8 = tb ∧ l / 8 = o)) :
    (stagedTask t gp msg n o tb st).1 p l = st.1 p l :=
  foldl_out Prod.fst _ (stagedCells gp o tb) (fun b s p l hn ↦ stagedBlockStep_out t gp _ tb o b s p l hn)
    gp.blocks st p l fun _ hb hc ↦ hn ⟨hc.1 ▸ hb, hc.2⟩

/-- **A staged task writes its cells in the window with the layers on the lane-major message.** -/
theorem stagedTask_in (gp : Gathered) (hok : gp.Ok) (h8 : 3 ≤ gp.logStep) (msg : Array K)
    (n o tb : Nat) (htb : tb < gp.step / 8) (st : Buf × Buf) (f : Buf) (p l : Nat)
    (hc : p / gp.B ∈ gp.blocks ∧ p % gp.step / 8 = tb ∧ l / 8 = o) :
    (stagedTask (AdditiveNtt.standard gp.D) gp msg n o tb st).1 p l =
      layers (AdditiveNtt.standard gp.D).twiddle gp.D gp.layer gp.g
        ((Source.lanes msg n).buf gp.B gp.firstRow gp.numNtts f) p l :=
  foldl_disjoint Prod.fst _ (stagedCells gp o tb) st.1 _
    (fun a b p l ha hb ↦ by unfold stagedCells at ha hb; omega)
    (fun b s p l hn ↦ stagedBlockStep_out _ gp _ tb o b s p l hn) gp.blocks
    (fun b _ s _ p l hc ↦ stagedBlockStep_in gp hok.layer_g h8 msg n tb o b htb s f p l hc)
    st gp.nodup_blocks (fun _ _ _ _ _ ↦ rfl) (p / gp.B) hc.1 p l ⟨rfl, hc.2⟩

/-- **A message source's stage is the group of the source's replicas**, from a buffer whose cells
of the residue hold `f0`'s. -/
theorem messageRows_spec (gp : Gathered) (hok : gp.Ok) (src : Source) (r : Nat) (hr : r < gp.step)
    (f f0 : Buf) (hs : ∀ p l, p / gp.B ∈ gp.blocks ∧ p % gp.step = r → f p l = f0 p l) :
    ∀ stage, messageRows gp src f r = some stage → ∀ b ∈ gp.blocks, ∀ i < 2 ^ gp.g, ∀ l,
      stage i l = src.buf gp.B gp.firstRow gp.numNtts f0 (b * gp.B + r + i * gp.step) l := by
  intro stage h b hb i hi l
  have hB : gp.firstBlock * gp.B = gp.firstRow := Nat.div_mul_cancel hok.first
  have hg := gp.group_row hok.layer_g b r i hr hi
  cases src with
  | inPlace =>
    have hg0 := gp.group_row hok.layer_g gp.firstBlock r i hr hi
    have hf : gp.firstBlock ∈ gp.blocks := by rw [mem_blocks] at hb ⊢; omega
    simp only [messageRows, Option.some.injEq] at h
    subst h
    simp only [gather, Source.buf]
    rw [hs _ l ⟨by rw [hg0.1]; exact hf, hg0.2.1⟩, hg.2.2.1, ← hB, Nat.add_assoc]
  | rows m =>
    simp only [messageRows, Option.some.injEq] at h
    subst h
    simp only [gather, Source.buf]
    rw [hg.2.2.1, ← hB, Nat.add_sub_cancel_left]
  | replicas => simp [messageRows] at h
  | lanes _ _ => simp [messageRows] at h

/-- The staged tasks of the chunks `cs`, in order: each chunk's octets, each octet's batches. -/
def stagedTasks (m : Nat) (cs : List (Nat × Nat)) : List (Nat × Nat) :=
  cs.flatMap fun c ↦ (List.range m).flatMap fun o ↦ (List.range' c.1 (c.2 - c.1)).map (o, ·)

theorem mem_stagedTasks (m n : Nat) (cs : List (Nat × Nat)) (hcs : IsChunking n cs) (o tb : Nat) :
    (o, tb) ∈ stagedTasks m cs ↔ o < m ∧ tb < n := by
  have h : tb ∈ cs.flatMap (fun c ↦ List.range' c.1 (c.2 - c.1)) ↔ tb < n := by
    rw [hcs, List.mem_range]
  simp only [stagedTasks, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at h ⊢
  constructor
  · rintro ⟨c, hc, o', ho', tb', htb', rfl, rfl⟩; exact ⟨ho', h.1 ⟨c, hc, htb'⟩⟩
  · rintro ⟨ho, htb⟩
    obtain ⟨c, hc, htb'⟩ := h.2 htb
    exact ⟨c, hc, o, ho, tb, htb', rfl, rfl⟩

theorem nodup_stagedTasks (m n : Nat) (cs : List (Nat × Nat)) (hcs : IsChunking n cs) :
    (stagedTasks m cs).Nodup := by
  have hn : (cs.flatMap fun c ↦ List.range' c.1 (c.2 - c.1)).Nodup := by rw [hcs]; exact List.nodup_range
  rw [List.nodup_flatMap] at hn
  unfold stagedTasks
  rw [List.nodup_flatMap]
  refine ⟨fun c hc ↦ ?_, hn.2.imp fun {a b} hab ↦ ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun o _ ↦ (hn.1 c hc).map fun _ _ h ↦ (Prod.mk.inj h).2, ?_⟩
    exact List.nodup_range.imp fun {a b} hab ↦ by
      simp only [Function.onFun, List.disjoint_left, List.mem_map]
      rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; exact hab (Prod.mk.inj h).1.symm
  · simp only [Function.onFun, List.disjoint_left, List.mem_flatMap, List.mem_map] at hab ⊢
    rintro _ ⟨_, _, x, hx, rfl⟩ ⟨_, _, y, hy, h⟩
    exact hab hx ((Prod.mk.inj h).2 ▸ hy)

/-- **A gathered pass leaves each row the window holds as the layers `layer, …, layer + g - 1` on
the source's replicas**, every lane of a row (the lanes of a lane-major message's rows), for every
chunking of its tasks. -/
theorem gatheredPass_eq (gp : Gathered) (hok : gp.Ok) (src : Source) (cs : List (Nat × Nat))
    (hcs : IsChunking (src.tasks gp.step) cs)
    (hlanes : ∀ msg n, src = .lanes msg n → 3 ≤ gp.logStep ∧ gp.numNtts % 8 = 0)
    (st : Buf × Buf) (p : Nat) (h1 : gp.firstRow ≤ p) (h2 : p < gp.firstRow + gp.held) (l : Nat)
    (hl : ∀ msg n, src = .lanes msg n → l < gp.numNtts) :
    (gatheredPass (AdditiveNtt.standard gp.D) gp src cs st).1 p l =
      layers (AdditiveNtt.standard gp.D).twiddle gp.D gp.layer gp.g
        (src.buf gp.B gp.firstRow gp.numNtts st.1) p l := by
  have hp := gp.mem_blocks_of hok p h1 h2
  have hB : gp.firstBlock * gp.B = gp.firstRow := Nat.div_mul_cancel hok.first
  have hfirst : ∀ b ∈ gp.blocks, gp.firstBlock ∈ gp.blocks := fun b hb ↦ by
    rw [mem_blocks] at hb ⊢; omega
  have hpr := Nat.mod_lt p gp.step_pos
  cases src with
  | lanes msg n =>
    obtain ⟨h8, hn8⟩ := hlanes msg n rfl
    have hl' := hl msg n rfl
    have hfold : gatheredPass (AdditiveNtt.standard gp.D) gp (.lanes msg n) cs st =
        (stagedTasks (gp.numNtts / 8) cs).foldl
          (fun st k ↦ stagedTask (AdditiveNtt.standard gp.D) gp msg n k.1 k.2 st) st := by
      simp only [gatheredPass, forEachChunk, stagedTasks, List.foldl_flatMap, List.foldl_map]
    rw [hfold]
    have htb : p % gp.step / 8 < gp.step / 8 := by
      have : 2 ^ 3 ∣ gp.step := Nat.pow_dvd_pow 2 h8
      omega
    exact foldl_disjoint Prod.fst _ (fun k p l ↦ p / gp.B ∈ gp.blocks ∧ p % gp.step / 8 = k.2 ∧ l / 8 = k.1)
      st.1 _ (fun a b p l ha hb ↦ Prod.ext (by omega) (by omega))
      (fun k s p l hn ↦ stagedTask_out _ gp msg n k.1 k.2 s p l hn) _
      (fun k hk s _ p l hc ↦ stagedTask_in gp hok h8 msg n k.1 k.2
        ((mem_stagedTasks _ _ cs hcs _ _).1 hk).2 s st.1 p l hc)
      st (nodup_stagedTasks _ _ cs hcs) (fun _ _ _ _ _ ↦ rfl) (l / 8, p % gp.step / 8)
      ((mem_stagedTasks _ _ cs hcs _ _).2 ⟨by omega, htb⟩) p l ⟨hp, rfl, rfl⟩
  | replicas | inPlace | rows m =>
    simp only [gatheredPass]
    rw [forEachChunk_eq _ cs hcs]
    refine foldl_disjoint Prod.fst _ (fun r p _ ↦ p / gp.B ∈ gp.blocks ∧ p % gp.step = r) st.1 _
      (fun a b p l ha hb ↦ by omega) (fun r s p l hn ↦ gatheredTask_out _ gp _ r s p l hn) _
      (fun r hr s hs p l hc ↦ gatheredTask_in gp hok _ r (List.mem_range.1 hr) s _ ?_ ?_ p l hc.1 hc.2)
      st List.nodup_range (fun _ _ _ _ _ ↦ rfl) (p % gp.step) (List.mem_range.2 hpr) p l ⟨hp, rfl⟩
    · exact messageRows_spec gp hok _ r (List.mem_range.1 hr) s.1 st.1 hs
    · intro h
      first
        | exact fun p l hb hr' ↦ hs p l ⟨hb, hr'⟩
        | simp [messageRows] at h

end ProverAsm.Model.Ntt

end
