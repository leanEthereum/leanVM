module

public import FieldAsm.Arm.Run

/-!
# The `E` product

`e_mul_neon_sha3.s` and `e_mul_neon.s` compute `x * y` in `E`.
-/

@[expose] public section

namespace FieldAsm.Arm

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.Arm

/-- `e_mul_neon_sha3.s` computes the `E` product. -/
theorem e_mul_neon_sha3 : EMul Code.Arm.eMulNeonSha3 eMulWrites := by
  intro _ x y s h0 h1 h2 h3 h4
  arm_e_close Code.Arm.eMulNeonSha3 h0 h1 h2 h3 h4

/-- `e_mul_neon.s` computes the `E` product. -/
theorem e_mul_neon : EMul Code.Arm.eMulNeon eMulWrites := by
  intro _ x y s h0 h1 h2 h3 h4
  arm_e_close Code.Arm.eMulNeon h0 h1 h2 h3 h4

end FieldAsm.Arm
