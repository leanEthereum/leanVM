module

public import FieldAsm.X64.Narrow
public import FieldAsm.X64.Unreduced
public import FieldAsm.X64.Inv
public import FieldAsm.X64.EInv
public import FieldAsm.X64.X8
public import FieldAsm.X64.X8Sums
public import FieldAsm.X64.DotBase
public import FieldAsm.X64.E4

/-!
# Root theorem witness for the x86-64 field fragments

Proves `FieldAsm.Statement.X64.Theorems` and pins its axioms to Lean's three standard ones.
-/

public section

namespace FieldAsm.X64

/-- **Every x86-64 field fragment computes `Spec`'s product.** -/
theorem theorems_hold : FieldAsm.Statement.X64.Theorems where
  eMulAvx512 := e_mul_avx512
  eMulAvx := e_mul_avx
  eSquareAvx := e_square_avx
  eMulKAvx := e_mul_k_avx
  kMulAvx := k_mul_avx
  eMulUnreducedAvx := e_mul_unreduced_avx
  eMulKUnreducedAvx := e_mul_k_unreduced_avx
  eReduceAvx := e_reduce_avx
  kInvAvx := k_inv_avx
  eInvAvx512 := e_inv_avx512
  eInvAvx := e_inv_avx
  e8MulAvx512 := e8_mul_avx512
  k8MulAvx512 := k8_mul_avx512
  e8MulSumAvx512 := e8_mul_sum_avx512
  sum8ReduceAvx512 := sum8_reduce_avx512
  mixed8AddAvx512 := mixed8_add_avx512
  mixed8MulAvx512 := mixed8_mul_avx512
  e8MulUnreducedAvx512 := e8_mul_unreduced_avx512
  mixed8ReduceAvx512 := mixed8_reduce_avx512
  dotBaseAvx512 := dot_base_avx512
  e4MulUnreducedAvx512 := e4_mul_unreduced_avx512
  e4MulAvx512 := e4_mul_avx512

/-- info: 'FieldAsm.X64.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FieldAsm.X64.theorems_hold

end FieldAsm.X64
