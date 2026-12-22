module

public import ProverAsm.Model.KeccakGkr.Open.SlotSlices
public import ProverAsm.Model.KeccakGkr.Open.SlotWeights
public import ProverAsm.Model.KeccakGkr.Open.Sumcheck
import Mathlib.Tactic.Ring

/-!
# `open::open` is the statement's `openProve`

`open_eq`: at the protocol's shape (`2^(P + 4)` steps, a committed state every `12` rounds), the
opening makes the moves of the statement's `openProve`, given the two claims at the instance
point (`AtInstance`) as their step sums and weights. The step sumcheck is `stepSumcheck_bind`, the
slot sumcheck `slotSumcheck_bind`; the tables they run on are the statement's by `stepSums_eq_spec`,
`slotWeights_getD` and `slotSlices_getD`.
-/

namespace ProverAsm.Model.KeccakGkr

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr LeanVM.Protocol.Verifier LeanVM Finset

@[expose] public section

/-! ## The shape -/

/-- The protocol's shape: `2^(P + 4)` steps, a committed state every `12` rounds. -/
abbrev shapeOf (P : ℕ) : Shape := ⟨P + 4, 12⟩

theorem log2Ceil_two : log2Ceil 2 = 1 := by decide

theorem log2Ceil_fifty : log2Ceil 50 = 6 := by decide

theorem segments_shapeOf (P : ℕ) : (shapeOf P).segments = 2 := by simp [Shape.segments]

theorem segLog_shapeOf (P : ℕ) : (shapeOf P).segLog = 1 := by
  rw [Shape.segLog, segments_shapeOf, log2Ceil_two]

theorem slotLog_shapeOf (P : ℕ) : (shapeOf P).slotLog = 6 := by
  rw [Shape.slotLog, Shape.slots, segments_shapeOf, log2Ceil_fifty]

theorem packVars_shapeOf (P : ℕ) : (shapeOf P).packVars = P := by simp [Shape.packVars]

theorem n_shapeOf (P : ℕ) : (shapeOf P).n = 2 ^ (P + 4) := by rw [Shape.n]

theorem keccakSegments_eq : keccakSegments = 2 := by decide

theorem keccakSegmentBits_eq : keccakSegmentBits = 1 := by decide

theorem qkeccakSlotBits_eq : qkeccakSlotBits = 6 := by decide

/-! ## The opening -/

/-- The statement's step sums depend on the weights of the `64` slots' `64` bits alone. -/
theorem stepSumsSpec_congr (col : ℕ → K) (h : ℕ) {W W' : ℕ → ℕ → E}
    (hW : ∀ o < 64, ∀ z < 64, W o z = W' o z) {x : ℕ} (hx : x < 2 ^ h) :
    (LeanVM.Prover.KeccakGkr.stepSums col h W).getD x 0 =
      (LeanVM.Prover.KeccakGkr.stepSums col h W').getD x 0 := by
  rw [stepSumsSpec_getD _ _ _ hx, stepSumsSpec_getD _ _ _ hx]
  exact Finset.sum_congr rfl fun o ho ↦ Finset.sum_congr rfl fun z hz ↦ by
    rw [hW o (Finset.mem_range.mp ho) z (Finset.mem_range.mp hz)]

/-- The statement's slice table at slot `o`, slice `z`. -/
def sliceTableAt (col : ℕ → K) (h : ℕ) (a : List E) (o z : ℕ) : E := ((sliceTable col h a).getD o #[]).getD z 0

/-- The pairs of slot tables of `64` slots, entry by entry. -/
theorem slotPairs_eq (a b : Array E) (ha : a.size = 64 * 64) (W S : ℕ → ℕ → E)
    (hW : ∀ o < 64, ∀ z < 64, b.getD (64 * o + z) 0 = W o z)
    (hS : ∀ o < 64, ∀ z < 64, a.getD (64 * o + z) 0 = S o z) :
    slotPairs a b = (List.range 64).map fun z ↦
      (Array.ofFn (n := 64) fun o ↦ W o.val z, Array.ofFn (n := 64) fun o ↦ S o.val z) := by
  have h64 : a.size / 64 = 64 := by rw [ha]
  refine List.map_congr_left fun z hz ↦ ?_
  have hz := List.mem_range.mp hz
  refine Prod.ext (Array.ext (by simp [h64]) fun o h1 _ ↦ ?_) (Array.ext (by simp [h64]) fun o h1 _ ↦ ?_)
  · rw [Array.size_ofFn, h64] at h1
    simp only [Array.getElem_ofFn]
    exact hW o h1 z hz
  · rw [Array.size_ofFn, h64] at h1
    simp only [Array.getElem_ofFn]
    exact hS o h1 z hz

theorem vec4_eq {a b c d a' b' c' d' : E} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    #v[a, b, c, d] = #v[a', b', c', d'] := by
  subst h1 h2 h3 h4; rfl

/-- `openProve` returning its point, the step's then the slot's challenges, and the slices it
sends. -/
def openProveRet (col : ℕ → K) (P : ℕ) (claim : KeccakClaim) (eq committedSums : Array E)
    (committedW blockW : ℕ → ℕ → E) (gamma : E) : Script Opening :=
  let h := P + 4
  let inputW := slotWeightOf (eqKernel (claim.point.drop P)) claim.weights.toArray 0 keccakSegments
  let inputSums := LeanVM.Prover.KeccakGkr.stepSums col h inputW
  let blockSums := LeanVM.Prover.KeccakGkr.stepSums col h blockW
  let pack := eqTable (claim.point.take P)
  let stepW := Array.ofFn (n := 2 ^ h) fun x ↦
    claim.mu.getD (x.val % 16) 0 * pack.getD (x.val / 16) 0
  let instanceSums := Array.ofFn (n := 2 ^ h) fun x ↦
    gamma * (committedSums.getD x.val 0 + gamma * blockSums.getD x.val 0)
  (sumcheckBy openRound openFold (List.replicate h none)
      ⟨1, [(stepW, inputSums), (eq, instanceSums)]⟩).bind fun y ↦
  let onInputs := ((y.2.pairs.getD 0 (#[], #[])).1).getD 0 0
  let onInstance := ((y.2.pairs.getD 1 (#[], #[])).1).getD 0 0
  let sl := sliceTable col h y.1
  let pairs := (List.range 64).map fun z ↦
    (Array.ofFn (n := 64) fun o ↦ onInputs * inputW o.val z +
        onInstance * gamma * (committedW o.val z + gamma * blockW o.val z),
      Array.ofFn (n := 64) fun o ↦ (sl.getD o.val #[]).getD z 0)
  (sumcheckBy openRound openFold (List.replicate qkeccakSlotBits none) ⟨1, pairs⟩).bind fun x ↦
  (Script.sendList (x.2.pairs.map fun p ↦ p.2.getD 0 0)).bind fun _ ↦
  Script.ret ⟨y.1 ++ x.1, x.2.pairs.map fun p ↦ p.2.getD 0 0⟩

/-- `openProveRet` makes `openProve`'s moves. -/
theorem openProveRet_moves (col : ℕ → K) (P : ℕ) (claim : KeccakClaim) (eq committedSums : Array E)
    (committedW blockW : ℕ → ℕ → E) (gamma : E) :
    (openProveRet col P claim eq committedSums committedW blockW gamma).bind (fun _ ↦ .ret ()) =
      openProve col P claim eq committedSums committedW blockW gamma := by
  unfold openProveRet openProve
  simp only [Script.bind_assoc, Script.ret_bind, Script.bind_ret_unit]

/-- **What `open::open` returns**: it is `openProveRet`, the statement's `openProve` returning the
step sumcheck's then the slot sumcheck's challenges as the point, and the `64` slices it sends. The
hypotheses are `open_eq`'s. -/
theorem open_eq_ret (P : ℕ) (hP : 5 ≤ P) (committed : Array K) (claim : KeccakClaim)
    (eq : Array E) (heq : eq.size = 2 ^ (P + 4))
    (atInstance : AtInstance) (committedSums : Array E) (committedW blockW : ℕ → ℕ → E)
    (hsums0 : ∀ x < 2 ^ (P + 4), atInstance.sums.getD (2 * x) 0 = committedSums.getD x 0)
    (hsums1 : ∀ x < 2 ^ (P + 4), atInstance.sums.getD (2 * x + 1) 0 =
      (LeanVM.Prover.KeccakGkr.stepSums (fun i ↦ committed.getD i 0) (P + 4) blockW).getD x 0)
    (hcw : ∀ o < 64, ∀ z < 64, atInstance.committedWeights.getD (64 * o + z) 0 = committedW o z)
    (hbw : ∀ o < 64, ∀ z < 64, atInstance.blockWeights.getD (64 * o + z) 0 = blockW o z) :
    «open» (shapeOf P) committed claim eq atInstance =
      Script.sampleE.bind fun gamma ↦
        openProveRet (fun i ↦ committed.getD i 0) P claim eq committedSums committedW blockW gamma := by
  set col : ℕ → K := fun i ↦ committed.getD i 0
  set inputs := slotWeights (shapeOf P) claim 0 (shapeOf P).segments
  set inputW := slotWeightOf (eqKernel (claim.point.drop P)) claim.weights.toArray 0 keccakSegments
  have hinputs : inputs.size = 4096 := by
    rw [size_slotWeights, slotLog_shapeOf]; rfl
  have hinputsW : ∀ o < 64, ∀ z < 64, inputs.getD (64 * o + z) 0 = inputW o z := by
    intro o ho z hz
    rw [slotWeights_getD _ _ _ _ (by rw [slotLog_shapeOf]; exact ho) hz, packVars_shapeOf,
      segments_shapeOf]
    show _ = slotWeightOf _ _ 0 keccakSegments o z
    rw [keccakSegments_eq]
  unfold «open» openProveRet
  dsimp only
  rw [show (Ps.sample : Script E) = Script.sampleE from rfl, n_shapeOf]
  refine congrArg (Script.bind Script.sampleE) (funext fun gamma ↦ ?_)
  -- the step sumcheck
  rw [stepSumcheck_bind (P + 4)
    (Array.ofFn (n := 2 ^ (P + 4)) fun x ↦
      claim.mu.getD (x.val % 16) 0 * (eqTable (claim.point.take P)).getD (x.val / 16) 0) eq
    (LeanVM.Prover.KeccakGkr.stepSums col (P + 4) inputW)
    (Array.ofFn (n := 2 ^ (P + 4)) fun x ↦ gamma * (committedSums.getD x.val 0 +
      gamma * (LeanVM.Prover.KeccakGkr.stepSums col (P + 4) blockW).getD x.val 0))
    (Array.size_ofFn ..) heq (Array.size_ofFn ..) (Array.size_ofFn ..) _ ?hrow]
  case hrow =>
    intro t ht
    have hstep := stepSums_eq_spec P committed [inputs] hP ht (k := 0) (by simp) (by rw [List.getD_cons_zero]; exact hinputs)
    simp only [List.length_singleton, one_mul, add_zero, List.getD_cons_zero] at hstep
    rw [row4]
    refine vec4_eq ?_ rfl (hstep.trans (stepSumsSpec_congr _ _ hinputsW ht)) ?_
    · rw [getD_ofFn_lt _ ht, packVars_shapeOf]
    · rw [getD_ofFn_lt _ ht, hsums0 t ht, hsums1 t ht]
  refine sumcheckBy_bind_congr _ _ _ _ _ _ fun y hy ↦ ?_
  rw [List.length_replicate] at hy
  dsimp only
  have hslices : (slotSlices (shapeOf P) committed y.1).size = 64 * 2 ^ 6 := by
    rw [size_slotSlices, slotLog_shapeOf, Nat.mul_comm]
  have hpoint : y.1.length = (shapeOf P).nLog := hy
  rw [slotSumcheck_bind 6 _ _ hslices (by rw [Array.size_ofFn, hinputs, hslices]; rfl),
    qkeccakSlotBits_eq, slotPairs_eq _ _ hslices _ (fun o z ↦ sliceTableAt col (P + 4) y.1 o z) ?hW ?hS]
  case hW =>
    intro o ho z hz
    rw [getD_ofFn_lt _ (by rw [hinputs]; omega), hinputsW o ho z hz, hcw o ho z hz, hbw o ho z hz]
  case hS =>
    intro o ho z hz
    rw [slotSlices_getD _ _ _ hpoint (by simp only; omega) (by rw [slotLog_shapeOf]; exact ho) hz,
      sliceTableAt, sliceTable_getD _ _ _ ho hz, n_shapeOf]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show o * 2 ^ (P + 4) + x = x + 2 ^ (P + 4) * o by ring]
  simp only [sliceTableAt]
  rfl

/-- **`open::open` is `openProve`**: at the protocol's shape, from a claim on the inputs, with the claims at the instance point (`AtInstance`) given by the committed
outputs' step sums `committedSums` and weights `committedW`, and the block's weights `blockW`
(whose step sums it holds), the opening draws `gamma` and makes `openProve`'s moves. -/
theorem open_eq (P : ℕ) (hP : 5 ≤ P) (committed : Array K) (claim : KeccakClaim)
    (eq : Array E) (heq : eq.size = 2 ^ (P + 4))
    (atInstance : AtInstance) (committedSums : Array E) (committedW blockW : ℕ → ℕ → E)
    (hsums0 : ∀ x < 2 ^ (P + 4), atInstance.sums.getD (2 * x) 0 = committedSums.getD x 0)
    (hsums1 : ∀ x < 2 ^ (P + 4), atInstance.sums.getD (2 * x + 1) 0 =
      (LeanVM.Prover.KeccakGkr.stepSums (fun i ↦ committed.getD i 0) (P + 4) blockW).getD x 0)
    (hcw : ∀ o < 64, ∀ z < 64, atInstance.committedWeights.getD (64 * o + z) 0 = committedW o z)
    (hbw : ∀ o < 64, ∀ z < 64, atInstance.blockWeights.getD (64 * o + z) 0 = blockW o z) :
    («open» (shapeOf P) committed claim eq atInstance).bind (fun _ ↦ .ret ()) =
      Script.sampleE.bind fun gamma ↦
        openProve (fun i ↦ committed.getD i 0) P claim eq committedSums committedW blockW gamma := by
  rw [open_eq_ret P hP committed claim eq heq atInstance committedSums committedW blockW hsums0 hsums1
    hcw hbw, Script.bind_assoc]
  exact congrArg _ (funext fun gamma ↦ openProveRet_moves _ _ _ _ _ _ _ gamma)

end

end ProverAsm.Model.KeccakGkr
