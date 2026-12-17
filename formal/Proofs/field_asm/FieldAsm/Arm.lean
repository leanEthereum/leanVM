module

public import FieldAsm.Arm.Narrow

/-!
# Root theorem witness for the AArch64 field fragments

Proves `FieldAsm.Statement.Arm.Theorems` and pins its axioms to Lean's three standard ones.
-/

public section

namespace FieldAsm.Arm

/-- **Every AArch64 field fragment computes `Spec`'s product.** -/
theorem theorems_hold : FieldAsm.Statement.Arm.Theorems where
  eMulNeonSha3 := e_mul_neon_sha3
  eMulNeon := e_mul_neon
  eSquareNeonSha3 := e_square_neon_sha3
  eSquareNeon := e_square_neon
  eMulKNeonSha3 := e_mul_k_neon_sha3
  eMulKNeon := e_mul_k_neon
  kMulNeonSha3 := k_mul_neon_sha3
  kMulNeon := k_mul_neon

/-- info: 'FieldAsm.Arm.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FieldAsm.Arm.theorems_hold

end FieldAsm.Arm
