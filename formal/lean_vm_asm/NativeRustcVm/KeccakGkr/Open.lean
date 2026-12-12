module

public import NativeVm.Math.Keccak.FirstClaim
import NativeRustcVm.Top.Phases
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The native Keccak opening

The Rust computes each lane's factor once and accumulates its contribution into a slice row.
It adds the input windows directly to the committed row, then checks two dot products. The
identities here relate those loops to the model's single, batched opening.
-/

namespace NativeRustcVm.KeccakGkr

open NativeVm NativeVm.Model NativeVm.Math.Keccak LeanVM.Protocol.Verifier
open NativeVm.Equiv.EW (toE_add toE_mul toE_zero toE_injective)
open Finset

@[expose] public section

/-- The factor on a lane, summed over the segments present in this slot block. -/
def slotLaneFactor (segments slots : Array EW) (lane : Nat) : EW :=
  sumE ((Array.range (slots.size / 25)).map fun segment ↦
    segments.getD segment 0 * slots.getD (25 * segment + lane) 0)

/-- Slice weights after accumulating the contributions of the first `n` lanes. -/
def slotRowPrefix (segments weights slots : Array EW) (n : Nat) : Array EW :=
  (Array.range 64).map fun z ↦ sumE ((Array.range n).map fun lane ↦
    slotLaneFactor segments slots lane * weights.getD (64 * lane + z) 0)

/-- Slice weights with the segment sum factored out of each lane. -/
def slotRow (segmentPoint weights slots : Array EW) : Array EW :=
  slotRowPrefix (eqKernel segmentPoint) weights slots 25

/-- Add the input word windows in place to the committed row at the opening. -/
def addInputWindows (gamma : EW) (rho slots row : Array EW) : Array EW :=
  wordsPrefix row keccakInputWords inputWordWindows (·.fromBit)
    (fun v win ↦ (gamma * rho.getD v 0) * slots.getD win.slot 0)

end

public section

theorem slotLaneFactor_sum (segments slots : Array EW) (lane : Nat) :
    (slotLaneFactor segments slots lane).toE =
      ∑ segment ∈ range (slots.size / 25),
        (segments.getD segment 0).toE * (slots.getD (25 * segment + lane) 0).toE := by
  simp only [slotLaneFactor, toE_sumE_map_range, toE_mul]

theorem slotLaneFactor_one (segments slots : Array EW) (lane : Nat) (hs : slots.size = 25) :
    slotLaneFactor segments slots lane = segments.getD 0 0 * slots.getD lane 0 := by
  apply toE_injective
  rw [slotLaneFactor_sum, hs, show 25 / 25 = 1 by decide, sum_range_one, toE_mul]
  simp only [Nat.mul_zero, Nat.zero_add]

theorem slotLaneFactor_two (segments slots : Array EW) (lane : Nat) (hs : slots.size = 50) :
    slotLaneFactor segments slots lane =
      segments.getD 0 0 * slots.getD lane 0 + segments.getD 1 0 * slots.getD (25 + lane) 0 := by
  apply toE_injective
  rw [slotLaneFactor_sum, hs, show 50 / 25 = 1 + 1 by decide, sum_range_succ, sum_range_one]
  simp only [toE_add, toE_mul, Nat.mul_zero, Nat.zero_add, Nat.mul_one]

theorem slotRowPrefix_size (segments weights slots : Array EW) (n : Nat) :
    (slotRowPrefix segments weights slots n).size = 64 := by
  simp [slotRowPrefix]

theorem slotRowPrefix_getD (segments weights slots : Array EW) (n : Nat) {z : Nat} (hz : z < 64) :
    (slotRowPrefix segments weights slots n).getD z 0 =
      sumE ((Array.range n).map fun lane ↦
        slotLaneFactor segments slots lane * weights.getD (64 * lane + z) 0) := by
  rw [slotRowPrefix, getD_map_range _ _ _ hz]

theorem slotRowPrefix_zero (segments weights slots : Array EW) {z : Nat} (hz : z < 64) :
    (slotRowPrefix segments weights slots 0).getD z 0 = 0 := by
  apply toE_injective
  rw [slotRowPrefix_getD _ _ _ _ hz, toE_sumE_map_range, sum_range_zero, toE_zero]

theorem slotRowPrefix_succ (segments weights slots : Array EW) (n : Nat) {z : Nat} (hz : z < 64) :
    (slotRowPrefix segments weights slots (n + 1)).getD z 0 =
      (slotRowPrefix segments weights slots n).getD z 0 +
        slotLaneFactor segments slots n * weights.getD (64 * n + z) 0 := by
  apply toE_injective
  simp only [toE_add, toE_mul, slotRowPrefix_getD _ _ _ _ hz, toE_sumE_map_range, sum_range_succ]

theorem slotRow_size (segmentPoint weights slots : Array EW) :
    (slotRow segmentPoint weights slots).size = 64 := by
  exact slotRowPrefix_size _ _ _ _

theorem slotRow_getD (segmentPoint weights slots : Array EW) {z : Nat} (hz : z < 64) :
    (slotRow segmentPoint weights slots).getD z 0 =
      sumE ((Array.range 25).map fun lane ↦
        slotLaneFactor (eqKernel segmentPoint) slots lane * weights.getD (64 * lane + z) 0) := by
  exact slotRowPrefix_getD _ _ _ _ hz

theorem keccakSlotRow_eq (logSteps : Nat) (claim : KeccakClaimW) (first count : Nat)
    (slots : Array EW) (hslots : 25 * (first + count) ≤ slots.size) :
    Model.keccakSlotRow logSteps claim first count slots =
      slotRow (claim.point.extract (logSteps - 4) claim.point.size) claim.weights
        (slots.extract (25 * first) (25 * (first + count))) := by
  apply Array.ext
  · rw [NativeVm.Math.Keccak.slotRow_size, slotRow_size]
  · intro z hz hz'
    have hz64 : z < 64 := by rwa [NativeVm.Math.Keccak.slotRow_size] at hz
    have hGetD :
        (Model.keccakSlotRow logSteps claim first count slots).getD z 0 =
          (slotRow (claim.point.extract (logSteps - 4) claim.point.size) claim.weights
            (slots.extract (25 * first) (25 * (first + count)))).getD z 0 := by
      apply toE_injective
      rw [slotRow_sum _ _ _ _ _ hz64, slotRow_getD _ _ _ hz64, toE_sumE_map_range, sum_comm]
      have hlen : (slots.extract (25 * first) (25 * (first + count))).size / 25 = count := by
        rw [Array.size_extract, min_eq_left hslots]
        omega
      refine sum_congr rfl fun lane hl ↦ ?_
      rw [toE_mul, slotLaneFactor_sum, hlen, sum_mul]
      refine sum_congr rfl fun segment hs ↦ ?_
      have hi : 25 * segment + lane <
          min (25 * (first + count)) slots.size - 25 * first := by
        rw [min_eq_left hslots]
        have := mem_range.1 hl
        have := mem_range.1 hs
        omega
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract, hi, ↓reduceIte]
      rw [show 25 * first + (25 * segment + lane) = 25 * (first + segment) + lane by omega]
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hz, Array.getElem?_eq_getElem hz'] at hGetD
    simpa only [Option.getD_some] using hGetD

theorem addInputWindows_size (gamma : EW) (rho slots row : Array EW) :
    (addInputWindows gamma rho slots row).size = row.size := by
  rw [addInputWindows, wordsPrefix_size]

theorem addInputWindows_getD (gamma : EW) (rho slots row : Array EW) (hrow : row.size = 64)
    {z : Nat} (hz : z < 64) :
    ((addInputWindows gamma rho slots row).getD z 0).toE =
      (row.getD z 0).toE + gamma.toE * ((Model.keccakInputSliceWeights rho slots).getD z 0).toE := by
  let Rel (a b : Array EW) : Prop :=
    z < a.size ∧ z < b.size ∧
      (a.getD z 0).toE = (row.getD z 0).toE + gamma.toE * (b.getD z 0).toE
  have hinit : Rel row (Array.replicate 64 0) := by
    refine ⟨by omega, by simpa using hz, ?_⟩
    simp [Array.getD_eq_getD_getElem?, hz, toE_zero]
  have hfold :
      Rel (addInputWindows gamma rho slots row) (Model.keccakInputSliceWeights rho slots) := by
    rw [addInputWindows, keccakInputSliceWeights_wordsPrefix]
    unfold wordsPrefix
    refine List.foldl_rel hinit fun v _ a b h ↦ ?_
    unfold addWindows
    refine List.foldl_rel h fun win _ a b ⟨ha, hb, hab⟩ ↦ ?_
    refine ⟨by rwa [windowPrefix_size], by rwa [windowPrefix_size], ?_⟩
    rw [windowPrefix_getD _ _ _ _ _ ha, windowPrefix_getD _ _ _ _ _ hb]
    by_cases hw : win.fromBit ≤ z ∧ z < win.fromBit + win.len
    · rw [ite_eq_left hw, ite_eq_left hw]
      simp only [toE_add, toE_mul, hab]
      ring
    · rw [ite_eq_right hw, ite_eq_right hw]
      exact hab
  exact hfold.2.2

/-- Move the outer factors out of the dot product, as the Rust implementation does. -/
theorem openingValue_eq (onInputs onInstance gamma : EW) (inputs committed rho slots slices : Array EW)
    (hi : inputs.size = 64) (hc : committed.size = 64) :
    onInputs * dot inputs slices + onInstance * gamma *
        dot (addInputWindows gamma rho slots committed) slices =
      dot ((Array.range kBits).map fun z ↦ onInputs * inputs.getD z 0 +
        onInstance * gamma *
          (committed.getD z 0 + gamma * (Model.keccakInputSliceWeights rho slots).getD z 0)) slices := by
  apply toE_injective
  simp only [toE_add, toE_mul, toE_dot_range, hi, addInputWindows_size, hc, Array.size_map,
    Array.size_range, show kBits = 64 from rfl, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun z hz ↦ ?_
  have hz64 : z < 64 := by have := mem_range.1 hz; omega
  rw [getD_map_range _ _ _ hz64, addInputWindows_getD _ _ _ _ hc hz64]
  simp only [toE_add, toE_mul]
  ring

/-- The transcript steps of the opening, with the native final check. -/
theorem keccakOpen_factored (logSteps : Nat) (inst : Array EW) (first claim : KeccakClaimW)
    (committed : EW) (inputs : Array EW × EW) :
    Model.keccakOpen logSteps inst first claim committed inputs = (do
      grind (grindingBits 2)
      let gamma ← sampleChallenge
      let (point, value) ← sumcheckPlain (claim.value + gamma * (committed + gamma * inputs.2)) 3
        (logSteps + qkeccakSlotBits)
      let slices ← readScalars kBits
      let step := point.extract 0 logSteps
      let slots := eqKernel (point.extract logSteps point.size)
      let onInputs := multilinearEval claim.mu (step.extract 0 4) *
        eqEval (claim.point.extract 0 (logSteps - 4)) (step.extract 4 step.size)
      let onInstance := eqEval inst step
      let inputsRow := Model.keccakSlotRow logSteps claim 0 keccakSegments slots
      let committedRow := Model.keccakSlotRow logSteps first 1 (keccakSegments - 1) slots
      require (onInputs * dot inputsRow slices + onInstance * gamma *
        dot (addInputWindows gamma inputs.1 slots committedRow) slices == value)
      pure (point, slices)) := by
  unfold Model.keccakOpen
  simp only [openingValue_eq, NativeVm.Math.Keccak.slotRow_size]

open NativeRustcVm.Top in
private theorem keccakLayer_gives (logSteps step : Nat) (claim : KeccakClaimW) :
    Gives (Model.verifyKeccakLayer logSteps step claim) (fun c ↦ c.point.size = claim.point.size) := by
  unfold Model.verifyKeccakLayer
  refine Gives.bind fun _ ↦ Gives.bind fun _ ↦ Gives.bind fun _ ↦ Gives.bind fun s ↦ ?_
  refine (sumcheck_size (polyEval _ s) 3 (claim.point.map some)).bind' fun (point, value) hp ↦ ?_
  simp only [Array.size_map] at hp
  gives
  exact hp

/-- One round of GKR preserves the number of point coordinates. -/
theorem keccakLayer_point_size {logSteps step : Nat} {claim next : KeccakClaimW}
    {s s' : TState} (h : (Model.verifyKeccakLayer logSteps step claim).run s = some (next, s')) :
    next.point.size = claim.point.size :=
  (keccakLayer_gives logSteps step claim).gives s next s' h

open NativeRustcVm.Top in
private theorem keccakLayers_gives (logSteps : Nat) :
    ∀ (steps : List Nat) (claim : KeccakClaimW),
      Gives (steps.foldlM (fun c step ↦ Model.verifyKeccakLayer logSteps step c) claim)
        (fun c ↦ c.point.size = claim.point.size)
  | [], _ => Gives.pure rfl
  | step :: steps, claim => by
    rw [List.foldlM_cons]
    exact (keccakLayer_gives logSteps step claim).bind' fun c' h ↦
      (keccakLayers_gives logSteps steps c').mono fun _ hc ↦ hc.trans h

/-- The layers preserve the position of the boundary between the pack and segment coordinates. -/
theorem keccakLayers_point_size {logSteps : Nat} {claim next : KeccakClaimW}
    {s s' : TState} (h : (Model.keccakLayers logSteps claim).run s = some (next, s')) :
    next.point.size = claim.point.size :=
  (keccakLayers_gives logSteps (List.range keccakDepth) claim).gives s next s' h

end

end NativeRustcVm.KeccakGkr
