module

public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Model.Ntt.Drivers.Transform
public import ProverAsm.Model.Ntt.Drivers.Encode
public import ProverAsm.Model.Ntt.Drivers.Openings
public import ProverAsm.Model.Ntt.Drivers.Rebuild
public import ProverAsm.Model.Ntt.Drivers.Run
public import ProverAsm.Model.Merkle.Ood.Commit
public import ProverAsm.Model.Merkle.Ood.Sample
public import ProverAsm.Model.Merkle.Open.Cut
public import ProverAsm.Contract.Commit.Merkle

/-!
# The commitment's contracts state the models' values

The contracts of `ProverAsm.Statement.Commit.X64` state what the entry points leave in the specification's terms
(`Commit/Spec.lean`); the Rust-shaped models compute it their own way. This module proves the two the same, so that
a machine proof that reaches a model's value discharges the contract:

- the stages: `col_layers`, the model's layers on a lane are `stagesBetween`'s stages;
- `twiddle`: `twiddleOf_eq`, the model's `AdditiveNtt.twiddle` of `standard(dim)`;
- `run_layers`: `twiddle_stageIn`, `standard(dim)`'s twiddles on a domain of `2^N` positions, `col_layersIn`,
  `runLayersAt_eq`, and `runLayersSub_eq` (`runLayersSub_eq_live` with `live`) for the model's `runLayersSub` on a
  sub-block, with a table of `standard(dim)`;
- the codeword: `codewordAt_eq`, `beforeDeepAt_eq`; for a lane-major message `lanesCodeword_eq`,
  `lanesBeforeDeep_eq` (what `encodeLaneMajor_eq` keeps), `transformLanes_C`, `transformLanes_G` (the window and the
  sink's rows of `transform_eq`), and the rows `rows` reads back (`rowsBeforeDeep_codewordAt`; `rows_whole` and
  `rowsNothing_codeword` give `lanesCodeword`);
- `commit_keeping`: `commitKeeping_spec`, the model's tree's root `treeRoot`, its nodes `treeNode` (so `cutNodes`, by
  `cutTreeModelAt_cutTreeAt`), its cut `cutOf`, and `commitKeeping_specNode`, the hypothesis of the model's
  `opening_eq`;
- `ood_sample`: `oodSample_contract`, the model's `oodSample` is `oodFast` on the zero-padded stack, whose value the
  contract states.

`stagesBetween_eq_ntt` and `beforeDeepAt_all` tie `stagesBetween` to the specification's `ntt` directly.
-/

@[expose] public section

namespace ProverAsm.Contract.Commit.Equiv

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Statement.Commit ProverAsm.Model.Ntt

/-! ## The stages -/

theorem stagesBetweenIn_lo (dim N lo : Nat) (a : Array K) : stagesBetweenIn dim N lo lo a = a := by
  cases lo with
  | zero => rfl
  | succ k => simp [stagesBetweenIn]

theorem stagesBetweenIn_succ (dim N lo k : Nat) (h : lo ≤ k) (a : Array K) :
    stagesBetweenIn dim N lo (k + 1) a =
      stagesBetweenIn dim N lo k (nttStage N k (stageTwiddles dim (k + (dim - N))) a) := by
  simp [stagesBetweenIn, Nat.not_lt.mpr h]

/-- `stagesBetween N` is `stagesBetweenIn N N`: the table's dimension the domain's. -/
theorem stagesBetweenIn_self (N lo : Nat) : stagesBetweenIn N N lo = stagesBetween N lo := rfl

theorem stagesBetween_self (N lo : Nat) (a : Array K) : stagesBetween N lo lo a = a :=
  stagesBetweenIn_lo N N lo a

theorem stagesBetween_succ (N lo k : Nat) (h : lo ≤ k) (a : Array K) :
    stagesBetween N lo (k + 1) a = stagesBetween N lo k (nttStage N k (stageTwiddles N k) a) := by
  rw [← stagesBetweenIn_self, stagesBetweenIn_succ N N lo k h, Nat.sub_self, Nat.add_zero]

theorem col_getD (N : Nat) (f : Buf) (l r : Nat) (hr : r < 2 ^ N) : (col N f l).getD r 0 = f r l := by
  simp [col, Array.getD_eq_getD_getElem?, hr]

theorem flatMap_congr_mem {α β : Type} (l : List α) (f g : α → List β) (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)]

theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → (∀ a b, b ∈ l₂ → R a b → S a b) →
      List.Forall₂ S l₁ l₂
  | _, _, .nil, _ => .nil
  | _, _, .cons hab hrest, h =>
    .cons (h _ _ List.mem_cons_self hab) (forall₂_imp_mem hrest fun a b hb ↦ h a b (List.mem_cons_of_mem _ hb))

/-- **The model's layers `first, …, first + c - 1` on a lane are the specification's stages `N - first - 1` down to
`N - first - c`.** -/
theorem col_layers (N : Nat) (hN : N ≤ 63) :
    ∀ (c first : Nat) (f : Buf) (l : Nat), first + c ≤ N →
      col N (layers (AdditiveNtt.standard N).twiddle N first c f) l =
        stagesBetween N (N - first - c) (N - first) (col N f l)
  | 0, first, f, l, _ => by rw [layers, Nat.sub_zero, stagesBetween_self]
  | c + 1, first, f, l, h => by
    have htw : ∀ b < 2 ^ first, (AdditiveNtt.standard N).twiddle first b =
        (stageTwiddles N (N - first - 1)).getD b 0 := fun b hb ↦ by
      rw [stageTwiddles_eq N (N - first - 1) hN (by omega) b
        (by rwa [show N - (N - first - 1 + 1) = first by omega]), show N - (N - first - 1) - 1 = first by omega]
    rw [layers, col_layers N hN c (first + 1) _ l (by omega), layerPass_col N first (by omega) _ htw f l,
      show N - (first + 1) - c = N - first - (c + 1) by omega, show N - (first + 1) = N - first - 1 by omega,
      ← stagesBetween_succ N _ _ (by omega), show N - first - 1 + 1 = N - first by omega]

/-- `ntt`'s stages are `stagesBetween`'s down to stage `0`. -/
theorem stagesBetween_eq_go (κ R : Nat) : ∀ k ≤ κ, ∀ a : Array K,
    stagesBetween (κ + R) 0 k a = ntt.go (nttTwiddles (κ + R) κ) κ R k a
  | 0, _, _ => rfl
  | k + 1, hk, a => by
    have htw : (nttTwiddles (κ + R) κ).getD k #[] = stageTwiddles (κ + R) k := by
      simp [nttTwiddles, Array.getD_eq_getD_getElem?, show k < κ by omega]
    rw [stagesBetween_succ _ 0 k (Nat.zero_le k)]
    simp only [ntt.go, htw]
    exact stagesBetween_eq_go κ R k (by omega) _

/-- **Every stage, from the replicated message, is the specification's `ntt`.** -/
theorem stagesBetween_eq_ntt (κ R : Nat) (lane : Array K) :
    stagesBetween (κ + R) 0 κ (replicated (κ + R) R lane) = ntt (nttTwiddles (κ + R) κ) κ R lane := by
  rw [ntt, ← stagesBetween_eq_go κ R κ (le_refl _), replicated, Nat.add_sub_cancel]

/-- **The codeword before no deep layer is the codeword.** -/
theorem beforeDeepAt_all (κ R : Nat) (lane : Nat → Array K) (r l : Nat) :
    beforeDeepAt (κ + R) R (κ + R) lane r l = codewordAt (κ + R) R lane r l := by
  rw [beforeDeepAt, codewordAt, Nat.sub_self, Nat.add_sub_cancel, stagesBetween_eq_ntt]

/-! ## `twiddle` and `run_layers` -/

/-- **`twiddle`'s contract returns the model's twiddle** of `standard(dim)`. -/
theorem twiddleOf_eq (dim layer block : Nat) (hdim : dim ≤ 63) (hl : layer < dim) (hb : block < 2 ^ layer) :
    twiddleOf dim layer block = (AdditiveNtt.standard dim).twiddle layer block := by
  rw [twiddle_eq dim layer block hdim hl hb, twiddleOf, show dim - layer - 1 + 1 = dim - layer by omega]

/-- The sub-block `sub` of `2^(N - outer)` rows of the words `buf`, `numNtts` a row, put at its place in the domain,
zero elsewhere: the buffer `runLayersAt` transforms. -/
def embed (N numNtts outer sub : Nat) (buf : List K) : Buf := fun p l ↦
  if p / 2 ^ (N - outer) = sub then buf.getD ((p % 2 ^ (N - outer)) * numNtts + l) 0 else 0

/-- **`standard(dim)`'s twiddles on a domain of `2^N` positions** (`N ≤ dim`): block `b` of layer `ℓ < N` takes
entry `b` of stage `(N - ℓ - 1) + (dim - N)` of the transform on `2^dim` positions, the stage `stagesBetweenIn dim N`
gives layer `ℓ` (stage `N - ℓ - 1` of the `2^N` positions). -/
theorem twiddle_stageIn (dim N layer b : Nat) (hdim : dim ≤ 63) (hN : N ≤ dim) (hl : layer < N) (hb : b < 2 ^ layer) :
    (AdditiveNtt.standard dim).twiddle layer b = (stageTwiddles dim (N - layer - 1 + (dim - N))).getD b 0 := by
  rw [show N - layer - 1 + (dim - N) = dim - layer - 1 by omega,
    stageTwiddles_eq dim (dim - layer - 1) hdim (by omega) b (by rwa [show dim - (dim - layer - 1 + 1) = layer by omega]),
    show dim - (dim - layer - 1) - 1 = layer by omega]

/-- `twiddle_stageIn` for the contract's `twiddleOf`: what `AdditiveNttF64::twiddle` returns. -/
theorem twiddleOf_stageIn (dim N layer b : Nat) (hdim : dim ≤ 63) (hN : N ≤ dim) (hl : layer < N) (hb : b < 2 ^ layer) :
    twiddleOf dim layer b = (stageTwiddles dim (N - layer - 1 + (dim - N))).getD b 0 := by
  rw [twiddleOf_eq dim layer b hdim (by omega) hb, twiddle_stageIn dim N layer b hdim hN hl hb]

/-- **The model's layers on a lane of a domain of `2^N` rows, with `standard(dim)`'s twiddles, are
`stagesBetweenIn dim N`'s stages.** -/
theorem col_layersIn (dim N : Nat) (hdim : dim ≤ 63) (hN : N ≤ dim) :
    ∀ (c first : Nat) (f : Buf) (l : Nat), first + c ≤ N →
      col N (layers (AdditiveNtt.standard dim).twiddle N first c f) l =
        stagesBetweenIn dim N (N - first - c) (N - first) (col N f l)
  | 0, first, f, l, _ => by rw [layers, Nat.sub_zero, stagesBetweenIn_lo]
  | c + 1, first, f, l, h => by
    rw [layers, col_layersIn dim N hdim hN c (first + 1) _ l (by omega),
      layerPass_col_of N first (by omega) _ _ (fun b hb ↦ twiddle_stageIn dim N first b hdim hN (by omega) hb) f l,
      show N - (first + 1) - c = N - first - (c + 1) by omega, show N - (first + 1) = N - first - 1 by omega,
      ← stagesBetweenIn_succ dim N _ _ (by omega), show N - first - 1 + 1 = N - first by omega]

/-- **`runLayersAt` is the model's layers from `first` on**, on the embedded sub-block, with `standard(dim)`'s
twiddles. -/
theorem runLayersAt_eq (dim N numNtts first outer sub : Nat) (buf : List K) (r l : Nat) (hdim : dim ≤ 63)
    (hN : N ≤ dim) (hf : first ≤ N) (hr : sub * 2 ^ (N - outer) + r < 2 ^ N) :
    runLayersAt dim N numNtts first outer sub buf r l =
      layers (AdditiveNtt.standard dim).twiddle N first (N - first) (embed N numNtts outer sub buf)
        (sub * 2 ^ (N - outer) + r) l := by
  have e := col_layersIn dim N hdim hN (N - first) first (embed N numNtts outer sub buf) l (by omega)
  rw [show N - first - (N - first) = 0 by omega] at e
  rw [runLayersAt, ← col_getD N (layers (AdditiveNtt.standard dim).twiddle N first (N - first)
    (embed N numNtts outer sub buf)) l _ hr, e]
  rfl

/-- The sub-block of the words `run_layers` reads (`src`, else `buf`) put at its place in the domain, zero
elsewhere. -/
def readG (N outer sub : Nat) (buf : Buf) (src : Option Buf) : Buf := fun p l ↦
  if p / 2 ^ (N - outer) = sub then src.getD buf (p % 2 ^ (N - outer)) l else 0

/-- The domain's layers on `readG`, with a table of `standard(dim)`, read back on the sub-block, are `runLayersAt`
of the list `input` the words read are. -/
theorem readG_layers (dim N numNtts first outer sub : Nat) (hdim : dim ≤ 63) (hN : N ≤ dim) (ho : outer ≤ first)
    (hf : first ≤ N) (hs : sub < 2 ^ outer)
    (buf : Buf) (src : Option Buf) (input : List K)
    (hin : ∀ i < 2 ^ (N - outer), ∀ j < numNtts, src.getD buf i j = input.getD (i * numNtts + j) 0) :
    ∀ i < 2 ^ (N - outer), ∀ j < numNtts,
      view N outer 0 sub (fun _ ↦ 0) id
        (layers (AdditiveNtt.standard dim).twiddle N first (N - first) (readG N outer sub buf src)) i j =
        runLayersAt dim N numNtts first outer sub input i j := by
  intro i hi j hj
  have hlt : sub * 2 ^ (N - outer) + i < 2 ^ N := by
    have := lt_pow_mul (m := N - outer) hs hi
    rwa [show outer + (N - outer) = N by omega] at this
  rw [runLayersAt_eq dim N numNtts first outer sub input i j hdim hN hf hlt]
  simp only [view, pow_zero, mul_one, Nat.add_zero, id]
  refine layers_congr _ N (N - first) first _ (embed N numNtts outer sub input) _ j (by omega) fun q _ ↦ ?_
  simp only [readG, embed]
  split
  · exact hin _ (Nat.mod_lt _ (Nat.two_pow_pos _)) j hj
  · rfl

/-- On the sub-block, `readG` is the view of the words read. -/
theorem readG_view (N outer sub : Nat) (buf : Buf) (src : Option Buf) :
    ∀ i < 2 ^ (N - outer), ∀ j, src.getD buf i j = view N outer 0 sub (fun _ ↦ 0) id (readG N outer sub buf src) i j :=
  fun i hi j ↦ by simp [view, readG, (div_mod_of_lt (a := sub) hi).1, (div_mod_of_lt (a := sub) hi).2]

/-- **The model's `run_layers` on a sub-block is the contract's `runLayersAt`**, with a table of `standard(dim)`:
on each row of the sub-block and lane below `numNtts`, when the words it reads (`src`, else `buf`) are the list
`input`'s. -/
theorem runLayersSub_eq (dim N numNtts first outer sub : Nat) (hdim : dim ≤ 63) (hN : N ≤ dim) (ho : outer ≤ first)
    (hf : first ≤ N) (hs : sub < 2 ^ outer) (buf : Buf) (src : Option Buf) (input : List K)
    (hin : ∀ i < 2 ^ (N - outer), ∀ j < numNtts, src.getD buf i j = input.getD (i * numNtts + j) 0) :
    ∀ i < 2 ^ (N - outer), ∀ j < numNtts,
      runLayersSub (AdditiveNtt.standard dim) buf src N first outer sub none i j =
        runLayersAt dim N numNtts first outer sub input i j := fun i hi j hj ↦ by
  rw [runLayersSub_viewIn dim N N first outer sub 0 (fun _ ↦ 0) id (fun _ ↦ by simp) (by omega) hN ho hf buf src _
    (readG_view N outer sub buf src) i hi j]
  exact readG_layers dim N numNtts first outer sub hdim hN ho hf hs buf src input hin i hi j hj

/-- **With `live`, the model's `run_layers` on a sub-block is the contract's `runLayersAt` on the live rows**, rows
of the sub-block, with a table of `standard(dim)`. -/
theorem runLayersSub_eq_live (dim N numNtts first outer sub : Nat) (hdim : dim ≤ 63) (hN : N ≤ dim)
    (ho : outer ≤ first) (hf : first ≤ N) (hs : sub < 2 ^ outer) (buf : Buf) (src : Option Buf) (input : List K)
    (hin : ∀ i < 2 ^ (N - outer), ∀ j < numNtts, src.getD buf i j = input.getD (i * numNtts + j) 0)
    (rows : List Nat) (hrows : ∀ r ∈ rows, r < 2 ^ (N - outer)) :
    ∀ i ∈ rows, ∀ j < numNtts,
      runLayersSub (AdditiveNtt.standard dim) buf src N first outer sub (some rows) i j =
        runLayersAt dim N numNtts first outer sub input i j := fun i hi j hj ↦ by
  have hblk : ∀ q, liveBlock (some rows) (N - first) q = true → q < 2 ^ (N - outer) := fun q hq ↦ by
    simp only [liveBlock, List.any_eq_true, beq_iff_eq] at hq
    obtain ⟨r, hr, hrq⟩ := hq
    have hpow : 2 ^ (N - outer) = 2 ^ (first - outer) * 2 ^ (N - first) := by
      rw [← Nat.pow_add, show first - outer + (N - first) = N - outer by omega]
    have h1 : r / 2 ^ (N - first) < 2 ^ (first - outer) :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (hpow ▸ hrows r hr)
    rw [hpow]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (hrq ▸ h1)
  rw [runLayersSub_liveIn dim N N first outer sub 0 (fun _ ↦ 0) id (fun _ ↦ by simp) (by omega) hN ho hf buf src _
    rows (fun q l hq ↦ readG_view N outer sub buf src q (hblk q hq) l) i hi j]
  exact readG_layers dim N numNtts first outer sub hdim hN ho hf hs buf src input hin i (hrows i hi) j hj

/-! ## The codeword -/

/-- **`codewordAt` is the model's codeword**: the layers from `start` on of the lanes' replicas. -/
theorem codewordAt_eq (N start : Nat) (hs : start ≤ N) (hN : N ≤ 63) (lane : Nat → Array K) (r l : Nat)
    (hr : r < 2 ^ N) :
    codewordAt N start lane r l = layers (AdditiveNtt.standard N).twiddle N start (N - start)
      (fun q l ↦ (lane l).getD (q % 2 ^ (N - start)) 0) r l := by
  obtain ⟨κ, rfl⟩ : ∃ κ, N = κ + start := ⟨N - start, by omega⟩
  rw [codewordAt, Nat.add_sub_cancel,
    ← codeword_col κ start hN (fun q l ↦ (lane l).getD (q % 2 ^ κ) 0) l (lane l) (fun p ↦ rfl),
    col_getD _ _ _ _ hr, Nat.add_sub_cancel]

/-- **`beforeDeepAt` is the model's codeword before its deep layers**: the layers `start, …, deep - 1`. -/
theorem beforeDeepAt_eq (N start deep : Nat) (hs : start ≤ deep) (hd : deep ≤ N) (hN : N ≤ 63)
    (lane : Nat → Array K) (r l : Nat) (hr : r < 2 ^ N) :
    beforeDeepAt N start deep lane r l = layers (AdditiveNtt.standard N).twiddle N start (deep - start)
      (fun q l ↦ (lane l).getD (q % 2 ^ (N - start)) 0) r l := by
  have e := col_layers N hN (deep - start) start (fun q l ↦ (lane l).getD (q % 2 ^ (N - start)) 0) l (by omega)
  rw [show N - start - (deep - start) = N - deep by omega] at e
  rw [beforeDeepAt, ← col_getD N (layers (AdditiveNtt.standard N).twiddle N start (deep - start)
    (fun q l ↦ (lane l).getD (q % 2 ^ (N - start)) 0)) l r hr, e]
  rfl

/-- A lane-major message's word is `laneMsg`'s. -/
theorem laneWord_eq (msg : Array K) (n rows numNtts j t : Nat) (hj : j < rows) :
    laneWord msg n rows numNtts j t = (laneMsg msg.toList n numNtts rows t).getD j 0 := by
  simp [laneWord, laneMsg, Array.getD_eq_getD_getElem?, hj, List.getD_eq_getElem?_getD]

/-- The replicas of a lane-major message, as `codewordAt` reads them. -/
theorem lanesBuf_eq (msg : Array K) (n numNtts B : Nat) (hB : 0 < B) :
    (fun q l ↦ laneWord msg n B numNtts (q % B) l) =
      fun q l ↦ (laneMsg msg.toList n numNtts B l).getD (q % B) 0 :=
  funext fun _ ↦ funext fun l ↦ laneWord_eq msg n B numNtts _ l (Nat.mod_lt _ hB)

/-- **The codeword `encode_lane_major` keeps whole is `codewordAt`** of the lanes `laneMsg`. -/
theorem lanesCodeword_eq (κ R : Nat) (hN : κ + R ≤ 63) (msg : Array K) (n numNtts q l : Nat) (hq : q < 2 ^ (κ + R)) :
    lanesCodeword κ R msg n numNtts q l = codewordAt (κ + R) R (laneMsg msg.toList n numNtts (2 ^ κ)) q l := by
  rw [codewordAt_eq (κ + R) R (by omega) hN _ q l hq, lanesCodeword, lanesBuf_eq _ _ _ _ (Nat.two_pow_pos κ),
    Nat.add_sub_cancel]

/-- **The codeword `encode_lane_major` keeps before its deep layers is `beforeDeepAt`.** -/
theorem lanesBeforeDeep_eq (κ R ds : Nat) (hs : R ≤ ds) (hd : ds ≤ κ + R) (hN : κ + R ≤ 63) (msg : Array K)
    (n numNtts q l : Nat) (hq : q < 2 ^ (κ + R)) :
    lanesBeforeDeep κ R ds msg n numNtts q l =
      beforeDeepAt (κ + R) R ds (laneMsg msg.toList n numNtts (2 ^ κ)) q l := by
  rw [beforeDeepAt_eq (κ + R) R ds hs hd hN _ q l hq, lanesBeforeDeep, lanesBuf_eq _ _ _ _ (Nat.two_pow_pos κ),
    Nat.add_sub_cancel]

/-- **`transform`'s codeword on a lane-major message is `codewordAt`**: `transform_eq`'s `C`. -/
theorem transformLanes_C (logD start firstRow numNtts : Nat) (hs : start ≤ logD) (hN : logD ≤ 63) (msg : Array K)
    (n : Nat) (f : Buf) (q l : Nat) (hq : q < 2 ^ logD) :
    layers (AdditiveNtt.standard logD).twiddle logD start (logD - start)
        (Source.buf (.lanes msg n) (2 ^ (logD - start)) firstRow numNtts f) q l =
      codewordAt logD start (laneMsg msg.toList n numNtts (2 ^ (logD - start))) q l := by
  have hb : Source.buf (.lanes msg n) (2 ^ (logD - start)) firstRow numNtts f =
      fun q l ↦ (laneMsg msg.toList n numNtts (2 ^ (logD - start)) l).getD (q % 2 ^ (logD - start)) 0 :=
    lanesBuf_eq msg n numNtts _ (Nat.two_pow_pos _)
  rw [codewordAt_eq logD start hs hN _ q l hq, hb]

/-- **`transform`'s state before the deep layers on a lane-major message is `beforeDeepAt`**: `transform_eq`'s
`G`. -/
theorem transformLanes_G (logD start deep firstRow numNtts : Nat) (hs : start ≤ deep) (hd : deep ≤ logD)
    (hN : logD ≤ 63) (msg : Array K) (n : Nat) (f : Buf) (q l : Nat) (hq : q < 2 ^ logD) :
    layers (AdditiveNtt.standard logD).twiddle logD start (deep - start)
        (Source.buf (.lanes msg n) (2 ^ (logD - start)) firstRow numNtts f) q l =
      beforeDeepAt logD start deep (laneMsg msg.toList n numNtts (2 ^ (logD - start))) q l := by
  have hb : Source.buf (.lanes msg n) (2 ^ (logD - start)) firstRow numNtts f =
      fun q l ↦ (laneMsg msg.toList n numNtts (2 ^ (logD - start)) l).getD (q % 2 ^ (logD - start)) 0 :=
    lanesBuf_eq msg n numNtts _ (Nat.two_pow_pos _)
  rw [beforeDeepAt_eq logD start deep hs hd hN _ q l hq, hb]

/-- The deep layers on the state before them give the codeword. -/
theorem finish_lanesBeforeDeep (κ R ds : Nat) (hs : R ≤ ds) (hd : ds ≤ κ + R) (hN : κ + R ≤ 63) (msg : Array K)
    (n numNtts q l : Nat) (hq : q < 2 ^ (κ + R)) :
    layers (AdditiveNtt.standard (κ + R)).twiddle (κ + R) ds (κ + R - ds) (lanesBeforeDeep κ R ds msg n numNtts) q l =
      codewordAt (κ + R) R (laneMsg msg.toList n numNtts (2 ^ κ)) q l := by
  have e := layers_add (AdditiveNtt.standard (κ + R)).twiddle (κ + R) (ds - R) (κ + R - ds) R
    fun q l ↦ laneWord msg n (2 ^ κ) numNtts (q % 2 ^ κ) l
  rw [show R + (ds - R) = ds by omega, show ds - R + (κ + R - ds) = κ + R - R by omega] at e
  rw [lanesBeforeDeep, ← e]
  exact lanesCodeword_eq κ R hN msg n numNtts q l hq

/-- **The rows `rows` reads back from a codeword kept before its deep layers are `codewordAt`'s**, when the kept
buffer is `encode_lane_major`'s (`encodeLaneMajor_eq`). -/
theorem rowsBeforeDeep_codewordAt (κ R : Nat) (hN : κ + R ≤ 63) (msg : Array K) (n numNtts : Nat) (w : Buf) (lr : Nat)
    (p : Plan) (hp : p.logD = κ + R) (hRd : R ≤ p.deepStart) (hds : p.deepStart ≤ p.logD) (hlr : p.logSub ≤ lr)
    (positions : List Nat) (hpos : ∀ q ∈ positions, q < 2 ^ p.logD) (scratch : Nat → Buf)
    (hw : ∀ q l, q < 2 ^ p.logD → l < numNtts → w (q % 2 ^ lr) l = lanesBeforeDeep κ R p.deepStart msg n numNtts q l) :
    List.Forall₂ (fun (row : Row) q ↦ ∀ l, l < numNtts →
        row l = codewordAt (κ + R) R (laneMsg msg.toList n numNtts (2 ^ κ)) q l)
      (rowsOf (.beforeDeep w lr p) positions scratch) positions := by
  refine forall₂_imp_mem (rows_beforeDeep w lr p hds hlr positions hpos scratch numNtts _ hw)
    fun row q hq h l hl ↦ ?_
  rw [h l hl]
  simp only [hp]
  exact finish_lanesBeforeDeep κ R p.deepStart hRd (hp ▸ hds) hN msg n numNtts q l (hp ▸ hpos q hq)

/-! ## `commit_keeping` -/

/-- **`commit_keeping`'s tree is the contract's**: the model's tree, for a message of `nLanes` whole lane blocks,
has the root `treeRoot`, the nodes `treeNode` from its cut up, the cut `cutOf` and `2^N` leaves. -/
theorem commitKeeping_spec (msg : List K) (logN ρ lanes b : Nat) (order : List Nat) (nLanes : Nat)
    (hsize : msg.length = nLanes * 2 ^ (logN - 6)) (hn1 : 1 ≤ nLanes) (hn64 : nLanes ≤ 64)
    (hl0 : 0 < lanes) (hl : lanes ≤ 512) (hh : logN - 6 + ρ ≤ 62) (hb : b ≤ logN - 6 + ρ)
    (hcut : ProverAsm.Model.Merkle.cutFrom ≤ 2 ^ (logN - 6 + ρ) → ProverAsm.Model.Merkle.cutLevels ≤ b)
    (hperm : order.Perm (List.range (2 ^ (logN - 6 + ρ - b)))) :
    ∃ t, ProverAsm.Model.Merkle.commitKeeping keccakF1600 msg.toArray logN ρ lanes b order = some t ∧
      t.root = treeRoot (logN - 6 + ρ) (X64.committedWord logN ρ msg) ∧
      t.cut = cutOf (logN - 6 + ρ) ∧ t.numLeaves = 2 ^ (logN - 6 + ρ) ∧
      ∀ j i, t.cut ≤ j → j ≤ logN - 6 + ρ → i < 2 ^ (logN - 6 + ρ - j) →
        t.node j i = treeNode (logN - 6 + ρ) (X64.committedWord logN ρ msg) j i := by
  obtain ⟨t, ht, hroot, hnode⟩ := ProverAsm.Model.Merkle.commitKeeping_root keccakF1600 msg.toArray msg.toArray
    logN ρ lanes b order nLanes (by simpa using hsize) hn1 hn64 (fun _ ↦ rfl) hl0 hl hh hb hcut hperm
  obtain ⟨hn, hc⟩ := ProverAsm.Model.Merkle.commitKeeping_shape keccakF1600 ht
  refine ⟨t, ht, hroot, ?_, hn, hnode⟩
  rw [hc, cutOf]
  have : 2 ^ (logN - 6 + ρ) ≥ ProverAsm.Model.Merkle.cutFrom ↔ 12 ≤ logN - 6 + ρ :=
    Nat.pow_le_pow_iff_right (by decide)
  by_cases h12 : 12 ≤ logN - 6 + ρ
  · simp only [this.2 h12, h12, ↓reduceIte]
  · simp only [mt this.1 h12, h12, ↓reduceIte]

/-- **`commit_keeping`'s tree meets `opening_eq`'s hypothesis**: its nodes from the cut up are the specification's
nodes of the committed word, so `CutTree::open` on it is the specification's pruned opening. -/
theorem commitKeeping_specNode (msg : List K) (logN ρ : Nat) (t : ProverAsm.Model.Merkle.CutTree)
    (hnode : ∀ j i, t.cut ≤ j → j ≤ logN - 6 + ρ → i < 2 ^ (logN - 6 + ρ - j) →
      t.node j i = treeNode (logN - 6 + ρ) (X64.committedWord logN ρ msg) j i) :
    ∀ j i, t.cut ≤ j → j ≤ logN - 6 + ρ → i < 2 ^ (logN - 6 + ρ - j) →
      t.node j i = ProverAsm.Model.Merkle.specNode keccakF1600 (X64.committedWord logN ρ msg) j i :=
  fun j i hc hj hi ↦ (hnode j i hc hj hi).trans
    (ProverAsm.Model.Merkle.buildTreeM_node keccakF1600 _ _ j i hj hi)

/-- **The model's tree's nodes are the contract's**, when it has `2^N` leaves, the cut `cut ≤ N` and the
specification's nodes from the cut up. -/
theorem cutTreeNodes_eq (t : ProverAsm.Model.Merkle.CutTree) (N : Nat) (word : Word) (hn : t.numLeaves = 2 ^ N)
    (hc : t.cut ≤ N) (hnode : ∀ j i, t.cut ≤ j → j ≤ N → i < 2 ^ (N - j) → t.node j i = treeNode N word j i) :
    ProverAsm.Contract.Commit.Merkle.cutTreeNodes t = cutNodes N t.cut word := by
  rw [ProverAsm.Contract.Commit.Merkle.cutTreeNodes, cutNodes, hn, Nat.log2_two_pow]
  refine flatMap_congr_mem _ _ _ fun l hl ↦ ?_
  have hl' := List.mem_range.mp hl
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by decide)]
  exact List.map_congr_left fun i hi ↦ hnode _ _ (by omega) (by omega) (List.mem_range.mp hi)

/-- **The model's `CutTree` in memory is the contract's `CutTreeAt`**, when it has `2^N` leaves, the cut `cut ≤ N`
and the specification's nodes from the cut up. -/
theorem cutTreeModelAt_cutTreeAt (d : DataMem) (p np : BitVec 64) (t : ProverAsm.Model.Merkle.CutTree) (N : Nat)
    (word : Word) (hn : t.numLeaves = 2 ^ N) (hc : t.cut ≤ N)
    (hnode : ∀ j i, t.cut ≤ j → j ≤ N → i < 2 ^ (N - j) → t.node j i = treeNode N word j i)
    (h : ProverAsm.Contract.Commit.Merkle.CutTreeModelAt d p np t) : CutTreeAt d p np N t.cut word := by
  obtain ⟨hv, hd, hcut, hleaves⟩ := h
  rw [cutTreeNodes_eq t N word hn hc hnode] at hv hd
  exact ⟨hv, hd, hcut, hn ▸ hleaves⟩

/-- **The cut tree's last node is the root**: the nodes from the cut `c ≤ N` up end with the top level's one
node, `treeRoot` (`CutTree::root` reads it). -/
theorem cutNodes_eq_append_root (N c : Nat) (word : Word) (hc : c ≤ N) :
    ∃ pre, cutNodes N c word = pre ++ [treeRoot N word] := by
  refine ⟨(List.range (N - c)).flatMap fun l ↦
    (List.range (2 ^ (N - (c + l)))).map fun i ↦ treeNode N word (c + l) i, ?_⟩
  rw [cutNodes, show N + 1 - c = N - c + 1 by omega, List.range_succ, List.flatMap_append,
    List.flatMap_singleton, show N - (c + (N - c)) = 0 by omega, show c + (N - c) = N by omega]
  congr 1

/-! ## `ood_sample` -/

theorem verifier_bind_assoc {α β γ : Type} (p : VerifierProgram α) (f : α → VerifierProgram β)
    (g : β → VerifierProgram γ) : (p.bind f).bind g = p.bind fun a ↦ (f a).bind g := by
  induction p with
  | ret a => rfl
  | fail => rfl
  | read k ih => exact congrArg VerifierProgram.read (funext ih)
  | sample k ih => exact congrArg VerifierProgram.sample (funext ih)
  | grind b k ih => exact congrArg (VerifierProgram.grind b) ih
  | commit h w r k ih => exact congrArg (VerifierProgram.commit h w r) ih
  | query i ps k ih => exact congrArg (VerifierProgram.query i ps) (funext ih)

theorem script_bind_assoc {α β γ : Type} (s : Script α) (f : α → Script β) (g : β → Script γ) :
    (s.bind f).bind g = s.bind fun a ↦ (f a).bind g := by
  induction s with
  | ret a => rfl
  | send x k ih => exact congrArg (Script.send x) ih
  | sample k ih => exact congrArg Script.sample (funext ih)
  | grind k ih => exact congrArg Script.grind ih
  | commit w k ih => exact congrArg (Script.commit w) ih
  | query k ih => exact congrArg Script.query (funext ih)

/-- **`sampledN` is the run's `n` samples**: the verifier's program sampling `n` challenges, against a script
receiving `n` challenges, runs on from the challenges and the sponge `sampledN` gives. -/
theorem runFrom_sampleN {α β : Type} (cs : List (Tree × Nat)) :
    ∀ (n : Nat) (sp : Sponge) (k : List E → VerifierProgram α) (s : List E → Script β),
      Id.run (runFrom (m := Id) keccakF1600 ((VerifierProgram.sampleChallenges n).bind k)
          (some ((Script.sampleN n).bind s)) sp cs) =
        Id.run (runFrom (m := Id) keccakF1600 (k (X64.sampledN sp n).1) (some (s (X64.sampledN sp n).1))
          (X64.sampledN sp n).2 cs)
  | 0, _, _, _ => rfl
  | n + 1, sp, k, s => by
    have hv : (VerifierProgram.sampleChallenges (n + 1)).bind k =
        .sample fun x ↦ (VerifierProgram.sampleChallenges n).bind fun xs ↦ k (x :: xs) := by
      show (VerifierProgram.bind (.sample fun x ↦ (VerifierProgram.sampleChallenges n).bind
        fun xs ↦ .ret (x :: xs)) k) = _
      exact congrArg VerifierProgram.sample (funext fun x ↦ verifier_bind_assoc _ _ _)
    have hs : (Script.sampleN (n + 1)).bind s =
        .sample fun x ↦ (Script.sampleN n).bind fun xs ↦ s (x :: xs) := by
      show (Script.bind (.sample fun x ↦ (Script.sampleN n).bind fun xs ↦ .ret (x :: xs)) s) = _
      exact congrArg Script.sample (funext fun x ↦ script_bind_assoc _ _ _)
    rw [hv, hs]
    exact runFrom_sampleN cs n _ _ _

/-- The stack padded with zeros to `2^μ` words: the stack `ood_sample`'s contract evaluates. -/
def padded (stack : List K) (μ : Nat) : Array K := Array.ofFn (n := 2 ^ μ) fun i ↦ stack.getD i.val 0

/-- **The model's `ood_sample` is `oodFast` on the zero-padded stack**, whose point and value the contract states,
when `mle` evaluates the zero-padded stack (lane B's `mleEvalPar_eq`). -/
theorem oodSample_contract (mle : Array K → List E → E) (stack : List K) (μ : Nat) (hlen : stack.length ≤ 2 ^ μ)
    (hmle : ∀ z : List E, z.length = μ →
      mle stack.toArray z = mleK (Array.ofFn (n := 2 ^ z.length) fun i ↦ stack.toArray.getD i 0) z) :
    ProverAsm.Model.Merkle.oodSample mle stack.toArray μ =
      (oodFast μ (padded stack μ)).bind fun r ↦ .ret ⟨0, r.1, r.2⟩ := by
  refine ProverAsm.Model.Merkle.oodSample_eq mle stack.toArray (padded stack μ) μ (by simp [padded])
    (fun i ↦ ?_) hmle
  by_cases hi : i < 2 ^ μ
  · simp [padded, Array.getD_eq_getD_getElem?, hi, List.getD_eq_getElem?_getD]
  · have : stack.length ≤ i := by omega
    simp [padded, Array.getD_eq_getD_getElem?, hi, List.getD_eq_getElem?_getD, List.getElem?_eq_none this]

end ProverAsm.Contract.Commit.Equiv

end
