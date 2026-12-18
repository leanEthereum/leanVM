module

public import FieldAsm.Arm.EMul

/-!
# The square, the product by `K`, and the `K` product

`e_square_neon*.s`, `e_mul_k_neon*.s` and `k_mul_neon*.s`, which read only the low doubleword of some inputs.
-/

@[expose] public section

namespace FieldAsm.Arm

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.Arm

/-- Proves `ESquare` of a fragment. -/
scoped macro "arm_e_square" code:ident : tactic => `(tactic| (
  intro _ x s h0 h1 h4
  obtain ⟨u, h1⟩ := exists_eq_q2 h1
  arm_e_close $code h0 h1 h4))

/-- Proves `EMulK` of a fragment. -/
scoped macro "arm_e_mul_k" code:ident : tactic => `(tactic| (
  intro _ x k s h0 h1 h2 h4
  obtain ⟨u, h1⟩ := exists_eq_q2 h1
  arm_e_close $code h0 h1 h2 h4))

/-- Proves `KMul` of a fragment. -/
scoped macro "arm_k_mul" code:ident : tactic => `(tactic| (
  intro _ a b s h0 h1 h2
  obtain ⟨u, h0⟩ := exists_eq_q2 h0
  obtain ⟨v, h1⟩ := exists_eq_q2 h1
  simp only [$code:ident]
  repeat arm_step
  refine runs_nil ⟨?_, by arm_keeps⟩
  simp only [vreg] at h0 h1 h2 ⊢
  arm_eval [h0, h1, h2]
  rw [fold_eq_reduceBV]
  simp only [bits, lane_mul]))

/-- `e_square_neon_sha3.s` computes the `E` square. -/
theorem e_square_neon_sha3 : ESquare Code.Arm.eSquareNeonSha3 eNarrowWrites := by
  arm_e_square Code.Arm.eSquareNeonSha3

/-- `e_square_neon.s` computes the `E` square. -/
theorem e_square_neon : ESquare Code.Arm.eSquareNeon eNarrowWrites := by
  arm_e_square Code.Arm.eSquareNeon

/-- `e_mul_k_neon_sha3.s` computes the product by `K`. -/
theorem e_mul_k_neon_sha3 : EMulK Code.Arm.eMulKNeonSha3 eNarrowWrites := by
  arm_e_mul_k Code.Arm.eMulKNeonSha3

/-- `e_mul_k_neon.s` computes the product by `K`. -/
theorem e_mul_k_neon : EMulK Code.Arm.eMulKNeon eNarrowWrites := by
  arm_e_mul_k Code.Arm.eMulKNeon

/-- `k_mul_neon_sha3.s` computes the `K` product. -/
theorem k_mul_neon_sha3 : KMul Code.Arm.kMulNeonSha3 kMulWrites := by
  arm_k_mul Code.Arm.kMulNeonSha3

/-- `k_mul_neon.s` computes the `K` product. -/
theorem k_mul_neon : KMul Code.Arm.kMulNeon kMulWrites := by
  arm_k_mul Code.Arm.kMulNeon

end FieldAsm.Arm
