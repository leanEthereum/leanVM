module

public import ProverAsm.Model.Ntt.Drivers.Encode
public import Mathlib.Data.List.SplitBy
public import Mathlib.Data.List.Forall2

/-!
# The rows read back

`AdditiveNttF64::rows(codeword, msg, positions)` (`crates/prover/pcs/src/ntt/openings.rs`): the rows
at the sorted `positions` of what an encode kept, back to back.

- `Codeword::Whole`: the rows copied out (`gather_rows`).
- `Codeword::BeforeDeep`: each sub-block of `2^log_sub` rows holding a queried row finishes its deep
  layers in scratch, only the blocks of the queried rows (`run_layers` with `live`), and the queried
  rows are copied out (`finished_rows`, `built_rows`).

`built_rows` groups the positions by their block (`chunk_by`, `List.splitBy`) and runs one pool task
per group (`parallel::chunks_mut` over the groups): the site's disjointness obligation is that
group `i` writes only its own rows of the output, from its own scratch. A task's scratch on entry is
the pool's (`scratch i`), and no result depends on it.

`rows_whole` and `rows_beforeDeep`: the rows read back are the codeword's.
-/

@[expose] public section

namespace ProverAsm.Model.Ntt

open LeanVM.Parameters LeanVM.Prover

/-- A row: its words by lane. -/
abbrev Row := Nat → K

/-- `chunk_by(|a, b| a >> lb == b >> lb)`: the runs of positions in one block of `2^lb` rows. -/
def blockRuns (lb : Nat) (positions : List Nat) : List (List Nat) :=
  positions.splitBy fun a b ↦ a / 2 ^ lb == b / 2 ^ lb

/-- `built_rows(n, lb, positions, build)`: run `i`'s block built into scratch by
`build i block live scratch`, then its rows copied out, in order. -/
def builtRows (lb : Nat) (positions : List Nat) (build : Nat → Nat → List Nat → Buf → Buf)
    (scratch : Nat → Buf) : List Row :=
  ((blockRuns lb positions).zipIdx).flatMap fun (run, i) ↦
    let live := run.map (· % 2 ^ lb)
    let out := build i (run.headD 0 / 2 ^ lb) live (scratch i)
    live.map fun pl l ↦ out pl l

/-- `finished_rows`: each queried sub-block, from `src i sub`, through its deep layers. -/
def finishedRows (p : Plan) (positions : List Nat) (src : Nat → Nat → Buf) (scratch : Nat → Buf) :
    List Row :=
  builtRows p.logSub positions (fun i sub live scr ↦
    runLayersSub (AdditiveNtt.standard p.logD) scr (some (src i sub)) p.logD p.deepStart p.deepStart sub
      (some live)) scratch

/-- `rows` of a codeword kept whole or before its deep layers. -/
def rowsOf (cw : Codeword) (positions : List Nat) (scratch : Nat → Buf) : List Row :=
  match cw with
  | .whole w _ => positions.map fun q l ↦ w q l
  | .beforeDeep w lr p => finishedRows p positions (fun _ sub r l ↦ w (sub * 2 ^ p.logSub % 2 ^ lr + r) l) scratch
  | .nothing _ _ => []

/-! ## The runs -/

theorem isChain_block {lb : Nat} : ∀ {run : List Nat},
    run.IsChain (fun a b ↦ (a / 2 ^ lb == b / 2 ^ lb) = true) → ∀ q ∈ run, q / 2 ^ lb = run.headD 0 / 2 ^ lb
  | [], _, q, hq => absurd hq List.not_mem_nil
  | [a], _, q, hq => by simp at hq; subst hq; rfl
  | a :: b :: rest, h, q, hq => by
    rw [List.isChain_cons_cons] at h
    have hab : a / 2 ^ lb = b / 2 ^ lb := by simpa using h.1
    rcases List.mem_cons.1 hq with rfl | hq
    · rfl
    · rw [isChain_block h.2 q hq]; simpa using hab.symm

/-- **The rows `built_rows` copies out are the target's**, when each run's build leaves its live
rows holding them. -/
theorem builtRows_eq (lb numNtts : Nat) (positions : List Nat) (build : Nat → Nat → List Nat → Buf → Buf)
    (scratch : Nat → Buf) (T : Buf)
    (hb : ∀ i run, run ∈ blockRuns lb positions → ∀ q ∈ run, ∀ l, l < numNtts →
      build i (run.headD 0 / 2 ^ lb) (run.map (· % 2 ^ lb)) (scratch i) (q % 2 ^ lb) l = T q l) :
    List.Forall₂ (fun (row : Row) q ↦ ∀ l, l < numNtts → row l = T q l)
      (builtRows lb positions build scratch) positions := by
  unfold builtRows
  conv_rhs => rw [← List.flatten_splitBy (fun a b ↦ a / 2 ^ lb == b / 2 ^ lb) positions]
  have key : ∀ (runs : List (List Nat)) (i0 : Nat), (∀ run ∈ runs, run ∈ blockRuns lb positions) →
      List.Forall₂ (fun (row : Row) q ↦ ∀ l, l < numNtts → row l = T q l)
        ((runs.zipIdx i0).flatMap fun (run, i) ↦
          (run.map (· % 2 ^ lb)).map fun pl l ↦
            build i (run.headD 0 / 2 ^ lb) (run.map (· % 2 ^ lb)) (scratch i) pl l) runs.flatten := by
    intro runs
    induction runs with
    | nil => intro _ _; simp
    | cons run rest ih =>
      intro i0 hrs
      simp only [List.zipIdx_cons, List.flatMap_cons, List.flatten_cons]
      refine List.rel_append ?_ (ih (i0 + 1) fun r hr ↦ hrs r (List.mem_cons_of_mem _ hr))
      rw [List.map_map, List.forall₂_map_left_iff]
      exact List.forall₂_same.2 fun q hq l hl ↦ hb i0 run (hrs run List.mem_cons_self) q hq l hl
  exact key _ 0 fun _ h ↦ h

/-! ## The rows are the codeword's -/

/-- **Rows read back from a codeword kept whole are the codeword's.** -/
theorem rows_whole (w : Buf) (p : Plan) (positions : List Nat) (scratch : Nat → Buf) (numNtts : Nat)
    (C : Buf) (hw : ∀ q ∈ positions, ∀ l, l < numNtts → w q l = C q l) :
    List.Forall₂ (fun (row : Row) q ↦ ∀ l, l < numNtts → row l = C q l)
      (rowsOf (.whole w p) positions scratch) positions := by
  simp only [rowsOf]
  rw [List.forall₂_map_left_iff]
  exact List.forall₂_same.2 fun q hq l hl ↦ hw q hq l hl

/-- **Rows read back from a codeword kept before its deep layers are the codeword's**: each queried
sub-block finishes its deep layers from what the encode kept. -/
theorem rows_beforeDeep (w : Buf) (lr : Nat) (p : Plan) (hds : p.deepStart ≤ p.logD) (hlr : p.logSub ≤ lr)
    (positions : List Nat) (hpos : ∀ q ∈ positions, q < 2 ^ p.logD) (scratch : Nat → Buf) (numNtts : Nat)
    (G : Buf) (hw : ∀ q l, q < 2 ^ p.logD → l < numNtts → w (q % 2 ^ lr) l = G q l) :
    List.Forall₂ (fun (row : Row) q ↦ ∀ l, l < numNtts →
        row l = layers (AdditiveNtt.standard p.logD).twiddle p.logD p.deepStart (p.logD - p.deepStart) G q l)
      (rowsOf (.beforeDeep w lr p) positions scratch) positions := by
  simp only [rowsOf, finishedRows]
  refine builtRows_eq _ _ _ _ _ _ fun i run hrun q hq l hl ↦ ?_
  have hchain := List.isChain_of_mem_splitBy hrun
  have hblk := isChain_block hchain
  set sub := run.headD 0 / 2 ^ p.logSub
  have hls : p.logD - p.deepStart = p.logSub := rfl
  have hq' : q = sub * 2 ^ p.logSub + q % 2 ^ p.logSub := by
    rw [← hblk q hq]; exact (Nat.div_add_mod' q _).symm
  have hqD := hpos q (List.flatten_splitBy (fun a b ↦ a / 2 ^ p.logSub == b / 2 ^ p.logSub) positions ▸
    List.mem_flatten_of_mem hrun hq)
  set f : Buf := fun q l ↦ w (q % 2 ^ lr) l
  have e := runLayersSub_live p.logD p.logD p.deepStart p.deepStart sub 0 (fun _ ↦ 0) id
    (fun _ ↦ pow_pos' 0) (by omega) le_rfl hds (scratch i)
    (some fun r l ↦ w (sub * 2 ^ p.logSub % 2 ^ lr + r) l) f (run.map (· % 2 ^ p.logSub))
    (fun r l' hr ↦ by
      have hr' : r < 2 ^ p.logSub := by
        simp only [liveBlock, List.any_eq_true, List.mem_map, beq_iff_eq] at hr
        obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ := hr
        rw [hls, Nat.div_eq_of_lt (Nat.mod_lt _ (pow_pos' _))] at hx
        exact (Nat.div_eq_zero_iff_lt (pow_pos' _)).1 hx.symm
      simp only [Option.getD_some, view, f, hls, Nat.pow_zero, Nat.mul_one, Nat.add_zero, id]
      rw [mod_pow_add sub r _ _ hlr hr'])
    (q % 2 ^ p.logSub) (List.mem_map_of_mem hq) l
  rw [e]
  simp only [view, hls, Nat.pow_zero, Nat.mul_one, Nat.add_zero, id]
  rw [← hq']
  exact layers_congr _ _ _ _ f G q l (by omega) fun q' hq'' ↦ hw q' l (hq''.lt (by omega) hqD) hl

end ProverAsm.Model.Ntt

end
