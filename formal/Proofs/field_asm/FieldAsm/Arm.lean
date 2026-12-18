module

public import FieldAsm.Arm.Narrow
public import FieldAsm.Arm.Unreduced
public import FieldAsm.Arm.Inv
public import FieldAsm.Arm.EInv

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
  kInvNeonSha3 := k_inv_neon_sha3
  kInvNeon := k_inv_neon
  eInvNeonSha3 := e_inv_neon_sha3
  eInvNeon := e_inv_neon
  eMulUnreducedNeonSha3 := e_mul_unreduced_neon_sha3
  eMulUnreducedNeon := e_mul_unreduced_neon
  eMulKUnreducedNeon := e_mul_k_unreduced_neon
  eReduceNeonSha3 := e_reduce_neon_sha3
  eReduceNeon := e_reduce_neon

/-- info: 'FieldAsm.Arm.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FieldAsm.Arm.theorems_hold

end FieldAsm.Arm
