module

public import FieldAsm.Arm.Run

/-!
# The `E` products before the reductions of `K`, and the reductions

`e_mul_unreduced_neon*.s` and `e_mul_k_unreduced_neon.s` leave carry-less products.

`e_reduce_neon*.s` reduces three of them.
-/

@[expose] public section

namespace FieldAsm.Arm

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.Arm

/-- Proves `EMulUnreduced` of a fragment. -/
scoped macro "arm_e_mul_unreduced" code:ident : tactic => `(tactic| (
  intro _ x y s h0 h1 h2 h3
  simp only [$code:ident]
  repeat arm_step
  refine runs_nil ⟨?_, ?_, ?_, by arm_keeps⟩
  all_goals
    simp only [vreg, pair_eq_q2] at h0 h1 h2 h3 ⊢
    arm_eval [h0, h1, h2, h3]
    simp only [clmul_bits, unreducedE]
    ac_rfl))

/-- `e_mul_unreduced_neon_sha3.s` computes the `E` product before the reductions of `K`. -/
theorem e_mul_unreduced_neon_sha3 : EMulUnreduced Code.Arm.eMulUnreducedNeonSha3 eMulUnreducedWrites := by
  arm_e_mul_unreduced Code.Arm.eMulUnreducedNeonSha3

/-- `e_mul_unreduced_neon.s` computes the `E` product before the reductions of `K`. -/
theorem e_mul_unreduced_neon : EMulUnreduced Code.Arm.eMulUnreducedNeon eMulUnreducedWrites := by
  arm_e_mul_unreduced Code.Arm.eMulUnreducedNeon

/-- `e_mul_k_unreduced_neon.s` computes the product by `K` before the reductions of `K`. -/
theorem e_mul_k_unreduced_neon : EMulKUnreduced Code.Arm.eMulKUnreducedNeon eMulKUnreducedWrites := by
  intro _ x k s h0 h1 h2
  obtain ⟨u, h1⟩ := exists_eq_q2 h1
  simp only [Code.Arm.eMulKUnreducedNeon]
  repeat arm_step
  refine runs_nil ⟨?_, ?_, ?_, by arm_keeps⟩
  all_goals
    simp only [vreg, pair_eq_q2] at h0 h1 h2 ⊢
    arm_eval [h0, h1, h2]
    exact clmul_bits _ _

/-- Proves `EReduce` of a fragment. -/
scoped macro "arm_e_reduce" code:ident : tactic => `(tactic| (
  intro _ v0 v1 v2 s h0 h1 h2 h4
  simp only [$code:ident]
  repeat arm_step
  refine runs_nil ⟨?_, ?_, by arm_keeps⟩
  all_goals simp only [vreg] at h0 h1 h2 h4 ⊢
  · arm_eval [h0, h1, h2, h4]
    simp only [pair, lane0_eq_low, fold_eq_reduceBV, bits_reduceK]
  · arm_eval [h0, h1, h2, h4]
    rw [fold_eq_reduceBV, bits_reduceK]))

/-- `e_reduce_neon_sha3.s` reduces three carry-less sums. -/
theorem e_reduce_neon_sha3 : EReduce Code.Arm.eReduceNeonSha3 eReduceWrites := by
  arm_e_reduce Code.Arm.eReduceNeonSha3

/-- `e_reduce_neon.s` reduces three carry-less sums. -/
theorem e_reduce_neon : EReduce Code.Arm.eReduceNeon eReduceWrites := by
  arm_e_reduce Code.Arm.eReduceNeon

end FieldAsm.Arm
