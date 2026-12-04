/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Obligations.RingPLe

  **`ring_switch`'s peak at its allowance** (track E's `RingPLe`, owed by K and T): `ringSwitchP ≤ 2^20` at the
  inputs step 6 returns. It feeds E's `walkP_le`, a `BoolVerdict` and `CompleteVerdict` fact; no `Ok` or safety
  module imports it.

  `ringAllow`, `RingPLe` and `BuiltFor` are E's (`Walk/Budget.lean`, `Walk/Stages.lean`). It sits beside `VkPLe`,
  since the fact it rests on, the 64 slices, is `verify_keccak`'s.

  **The bound.** `ring_switch`'s `s` is the openings' `inputs.2`, the slices `verify_keccak` reads by
  `next_scalars(64)`, so it has 64 elements on every layout (`keccakPhase_slices`; `BuiltFor` is not needed).
  `ringSwitchP n ≤ 1504 + 16 n` (`ringSwitchP_le`), every allocation charged `alignSize x ≤ x + 24`: the challenges,
  the coefficients (64 `E`s), the powers and the images (`n` `E`s), the coefficients and the images dominating.

  ## Main results

  * `verifyKeccak_slices`, `keccakPhase_slices`, `ringSwitchP_le`
  * `ringPLe : RingPLe`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.RingSwitch
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Obligations.VkPLe
import Rv64mc.Model.Walk

namespace Rv64mc.ProofF.Keccak.VerifyKeccak.Obligations

open Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Walk (BuiltFor RingPLe ringAllow)

/-! ## The slices -/

/-- **`verify_keccak`'s slices are 64**: the openings' `inputs.2` is `next_scalars(64)`'s, at every shape. -/
theorem verifyKeccak_slices (sh : Model.KeccakShape) (inst output : List E) :
    Model.Returns (Model.verifyKeccakRust sh inst output) fun o => o.inputs.2.length = 64 := by
  unfold Model.verifyKeccakRust
  repeat
    first
    | exact Model.Returns.bind (Model.Returns.nextScalars 64) fun _ hs =>
        Model.Returns.bindAll fun _ => Model.Returns.pure hs
    | refine Model.Returns.bindAll fun _ => ?_
    | split

/-- **Step 6's slices are 64**: `keccakPhaseRust` returns `verify_keccak`'s openings. -/
theorem keccakPhase_slices (l : Model.LayoutRust) (evs : List (List E × List E)) :
    Model.Returns (Model.keccakPhaseRust l evs) fun ko => ko.1.inputs.2.length = 64 := by
  unfold Model.keccakPhaseRust
  repeat
    first
    | exact Model.Returns.bind (verifyKeccak_slices _ _ _) fun _ hs =>
        Model.Returns.bindAll fun _ => Model.Returns.pure hs
    | refine Model.Returns.bindAll fun _ => ?_

/-! ## The peak -/

private theorem allocP_le (x : Nat) : allocP x ≤ x + 24 := by
  unfold allocP alignSize alignUp minSize; split <;> omega

private theorem alignSize_le (x : Nat) : alignSize x ≤ x + 24 := by
  unfold alignSize alignUp minSize; omega

/-- **`ring_switch`'s peak** for `n` elements of `s`: at most `1504 + 16 n`. -/
theorem ringSwitchP_le (n : Nat) : ringSwitchP n ≤ 1504 + 16 * n := by
  have hE : GenF.Layouts.E.byteSize = 16 := rfl
  have h1 := alignSize_le (GenF.Layouts.E.byteSize * 16)
  have h2 := alignSize_le (GenF.Layouts.E.byteSize * 64)
  have h3 := alignSize_le (GenF.Layouts.E.byteSize * 8)
  have h4 := allocP_le (GenF.Layouts.E.byteSize * n)
  rw [hE] at h1 h2 h3 h4
  unfold ringSwitchP; rw [hE]; omega

/-- **`ring_switch`'s peak fits `2^20`** (E's `RingPLe`): `ringSwitchP_le` at the 64 slices. -/
theorem ringPLe : RingPLe := by
  intro _ l evs t t' ko _ h
  have hs := keccakPhase_slices l evs t ko t' h
  have := ringSwitchP_le 64
  rw [hs]; unfold ringAllow; omega

example : Rv64mc.ProofF.Walk.RingPLe := ringPLe

end Rv64mc.ProofF.Keccak.VerifyKeccak.Obligations

/--
info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.Obligations.ringPLe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.Obligations.ringPLe
