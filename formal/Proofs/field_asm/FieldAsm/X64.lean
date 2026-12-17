module

public import FieldAsm.X64.Narrow
public import FieldAsm.X64.X8
public import FieldAsm.X64.X8Sums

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
  e8MulAvx512 := e8_mul_avx512
  k8MulAvx512 := k8_mul_avx512
  e8MulSumAvx512 := e8_mul_sum_avx512
  sum8ReduceAvx512 := sum8_reduce_avx512
  mixed8AddAvx512 := mixed8_add_avx512
  mixed8ReduceAvx512 := mixed8_reduce_avx512

/-- info: 'FieldAsm.X64.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FieldAsm.X64.theorems_hold

end FieldAsm.X64
