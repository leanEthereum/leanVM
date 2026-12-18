module

public import FieldAsm.X64.EMul

/-!
# The products before the reductions of `K`, and the reductions

`e_mul_unreduced_avx.s`, `e_mul_k_unreduced_avx.s` and `e_reduce_avx.s`.
-/

@[expose] public section

namespace FieldAsm.X64

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.X64

/-- `e_mul_unreduced_avx.s` computes the `E` product before the reductions of `K`. -/
theorem e_mul_unreduced_avx : EMulUnreduced Code.X64.eMulUnreducedAvx eMulUnreducedWrites := by
  intro _ x y s h0 h1 h2 h3
  simp only [Runs, Code.X64.eMulUnreducedAvx]
  repeat field_step
  refine wp_nil ⟨?_, ?_, ?_, by field_keeps⟩
  all_goals simp only [xmm, pair_eq_q2, bits] at h0 h1 h2 h3 ⊢
  all_goals field_eval [h0, h1, h2, h3]
  all_goals
    rw [← q2_high_low (unreducedE _ x y)]
    simp only [unreducedE, ← clmul_bits, bits, clmul_xor_left, clmul_xor_right, high_xor, low_xor]
    congr 1
  -- The nine products as atoms, which `ac_nf` then sorts without unfolding them.
  all_goals
    generalize x.c0.lane.toBitVec.clmul y.c0.lane.toBitVec = p00, x.c0.lane.toBitVec.clmul y.c1.lane.toBitVec = p01,
      x.c0.lane.toBitVec.clmul y.c2.lane.toBitVec = p02, x.c1.lane.toBitVec.clmul y.c0.lane.toBitVec = p10,
      x.c1.lane.toBitVec.clmul y.c1.lane.toBitVec = p11, x.c1.lane.toBitVec.clmul y.c2.lane.toBitVec = p12,
      x.c2.lane.toBitVec.clmul y.c0.lane.toBitVec = p20, x.c2.lane.toBitVec.clmul y.c1.lane.toBitVec = p21,
      x.c2.lane.toBitVec.clmul y.c2.lane.toBitVec = p22
    field_cancel

/-- `e_mul_k_unreduced_avx.s` computes the product by `K` before the reductions of `K`. -/
theorem e_mul_k_unreduced_avx : EMulKUnreduced Code.X64.eMulKUnreducedAvx eMulKUnreducedWrites := by
  intro _ x k s h0 h1 h2
  obtain ⟨u, h1⟩ := exists_eq_q2 h1
  obtain ⟨v, h2⟩ := exists_eq_q2 h2
  simp only [Runs, Code.X64.eMulKUnreducedAvx]
  repeat field_step
  refine wp_nil ⟨?_, ?_, ?_, by field_keeps⟩
  all_goals simp only [xmm, pair_eq_q2] at h0 h1 h2 ⊢
  all_goals field_eval [h0, h1, h2]
  all_goals rw [← clmul_bits, q2_high_low]

/-- `e_reduce_avx.s` reduces three 128-bit values. -/
theorem e_reduce_avx : EReduce Code.X64.eReduceAvx eReduceWrites := by
  intro _ v0 v1 v2 s h0 h1 h2 h4
  rw [← q2_high_low v0] at h0
  rw [← q2_high_low v1] at h1
  rw [← q2_high_low v2] at h2
  simp only [Runs, Code.X64.eReduceAvx]
  repeat field_step
  refine wp_nil ⟨?_, ?_, by field_keeps⟩
  all_goals simp only [xmm, pair_eq_q2, bits_reduceK] at h0 h1 h2 h4 ⊢
  all_goals field_eval [h0, h1, h2, h4]
  all_goals simp only [← spill_fold_eq_reduceBV, BitVec.xor_assoc]

end FieldAsm.X64
