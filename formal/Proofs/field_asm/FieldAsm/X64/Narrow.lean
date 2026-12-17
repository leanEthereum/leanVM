module

public import FieldAsm.X64.EMul

/-!
# The square, the product by `K`, and the `K` product

`e_square_avx.s`, `e_mul_k_avx.s` and `k_mul_avx.s`, which read only the low quadword of some inputs.
-/

@[expose] public section

namespace FieldAsm.X64

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.X64

/-- `e_square_avx.s` computes the `E` square. -/
theorem e_square_avx : ESquare Code.X64.eSquareAvx eNarrowWrites := by
  intro _ x s h0 h1 h4
  obtain ⟨u, h1⟩ := exists_eq_q2 h1
  field_e_close Code.X64.eSquareAvx h0 h1 h4

/-- `e_mul_k_avx.s` computes the product by `K`. -/
theorem e_mul_k_avx : EMulK Code.X64.eMulKAvx eNarrowWrites := by
  intro _ x k s h0 h1 h2 h4
  obtain ⟨u, h1⟩ := exists_eq_q2 h1
  obtain ⟨v, h2⟩ := exists_eq_q2 h2
  field_e_close Code.X64.eMulKAvx h0 h1 h2 h4

/-- `k_mul_avx.s` computes the `K` product. -/
theorem k_mul_avx : KMul Code.X64.kMulAvx kMulWrites := by
  intro _ a b s h0 h1 h4
  obtain ⟨u, h0⟩ := exists_eq_q2 h0
  obtain ⟨v, h1⟩ := exists_eq_q2 h1
  simp only [Runs, Code.X64.kMulAvx]
  repeat field_step
  refine wp_nil ⟨?_, by field_keeps⟩
  simp only [xmm, bits] at h0 h1 h4 ⊢
  field_eval [h0, h1, h4]
  rw [spill_fold_eq_reduceBV]
  field_limb

end FieldAsm.X64
