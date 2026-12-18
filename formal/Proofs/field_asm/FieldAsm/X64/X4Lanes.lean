module

public import FieldAsm.X64.X4

/-!
# The four-lane AVX2 products

`k4_mul_avx2.s` computes four `K` products, and `e4_mul_split_avx2.s` four `E` products before the reductions.

`mixed4_reduce_avx2.s` reduces each lane, and `e4LaneMulAvx2` runs the split products and the reduction in turn.

`e4_mul_sum_avx2.s` and `mixed4_add_avx2.s` add products to accumulators, `mixed4_mul_avx2.s` computes them alone.

`sum4_reduce_avx2.s` adds an accumulator's two blocks and reduces.

Each proof goes block by block: block `j` holds lanes `2j` and `2j + 1`.
-/

@[expose] public section

namespace FieldAsm.X64

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.X64

/-- Block `0` of `quad f` holds lanes `0` and `1`. -/
theorem block_quad_lo (f : Fin 4 → K) : (quad f).lane 128 0 = q2 (bits (f 1)) (bits (f 0)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [quad, q2, BitVec.lane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
    Bool.true_and, Nat.mul_zero, Nat.zero_add]
  by_cases h : i < 64 <;> simp [h, show i - 64 < 64 by omega]

/-- Block `1` of `quad f` holds lanes `2` and `3`. -/
theorem block_quad_hi (f : Fin 4 → K) : (quad f).lane 128 1 = q2 (bits (f 3)) (bits (f 2)) := by
  simp only [quad, q2, BitVec.lane]
  repeat rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
  exact BitVec.extractLsb'_eq_self

/-- The reduction through the spill table, in the order the AVX2 lane products add its terms. -/
theorem spill_fold_eq_reduceBV_lane (hi lo : BitVec 64) :
    (spill.lane 8 (hi >>> 60).toNat).setWidth 64 ^^^ (lo ^^^ (hi ^^^ hi <<< 1)) ^^^ (hi ^^^ hi <<< 1) <<< 3 =
      reduceBV hi lo := by
  rw [← spill_fold_eq_reduceBV]
  ac_rfl

/-- `k4_mul_avx2.s` computes four `K` products. -/
theorem k4_mul_avx2 : K4Mul Code.X64.k4MulAvx2 k4MulWrites := by
  intro _ a b s h0 h1 h4
  simp only [ymm] at h0 h1 h4
  simp only [Runs, Code.X64.k4MulAvx2]
  repeat field_step
  refine wp_nil ⟨eq_of_blocks2 ?_ ?_, by field_keeps⟩
  all_goals
    simp only [ymm, get_setAvxReg_ymm, reduceCtorEq, ite_true, ite_false, block_xor, block_clmulLanes,
      block_unpackQwords, block_mapLanes, block_shuffleBytes, block_addLanes, two_blocks_lo, two_blocks_hi,
      block_spill4, h0, h1, h4, block_quad_lo, block_quad_hi, mul4]
    field_eval []
    simp only [addLanes_q2]
    simp only [add_self_eq_shiftLeft, q2_xor, mapLanes_q2]
    rw [spill_fold_eq_reduceBV_lane, spill_fold_eq_reduceBV_lane]
    refine congr (congrArg q2 ?_) ?_
  all_goals simp only [bits]
  all_goals exact (lane_mul _ _).symm

/-- `mixed4_mul_avx2.s` computes four `E` by `K` products, unreduced. -/
theorem mixed4_mul_avx2 : Mixed4Mul Code.X64.mixed4MulAvx2 mixed4MulWrites := by
  intro _ c k s h0 h1 h2 h3
  simp only [ymm] at h0 h1 h2 h3
  simp only [Runs, Code.X64.mixed4MulAvx2]
  repeat field_step
  refine wp_nil ⟨?_, ?_, ?_, ?_, ?_, ?_, by field_keeps⟩
  all_goals
    refine eq_of_blocks2 ?_ ?_
  all_goals
    simp only [ymm, get_setAvxReg_ymm, reduceCtorEq, ite_true, ite_false, block_clmulLanes, two_blocks_lo,
      two_blocks_hi, block_quad_lo, block_quad_hi, evens4, odds4, block_append_lo, block_append_hi, zip4,
      Function.comp_apply, h0, h1, h2, h3]
    field_eval []
    simp only [q2_high_low, clmul_bits]

/-- `mixed4_add_avx2.s` adds four `E` by `K` products, unreduced, to the accumulators. -/
theorem mixed4_add_avx2 : Mixed4Add Code.X64.mixed4AddAvx2 mixed4AddWrites := by
  intro _ c k e0 e1 e2 o0 o1 o2 s h0 h1 h2 h3 h8 h9 h10 h11 h12 h13
  simp only [ymm] at h0 h1 h2 h3 h8 h9 h10 h11 h12 h13
  simp only [Runs, Code.X64.mixed4AddAvx2]
  repeat field_step
  refine wp_nil ⟨?_, ?_, ?_, ?_, ?_, ?_, by field_keeps⟩
  all_goals
    refine eq_of_blocks2 ?_ ?_
  all_goals
    simp only [ymm, get_setAvxReg_ymm, reduceCtorEq, ite_true, ite_false, block_xor, block_clmulLanes,
      two_blocks_lo, two_blocks_hi, block_quad_lo, block_quad_hi, evens4, odds4, block_append_lo, block_append_hi,
      zip4, Function.comp_apply, h0, h1, h2, h3, h8, h9, h10, h11, h12, h13]
    field_eval []
    simp only [q2_high_low, clmul_bits]

-- Opaque `clmulK` keeps `field_cancel`'s `ac_nf` from unfolding the carry-less products, which recurses too deep.
attribute [local irreducible] clmulK in
/-- `e4_mul_split_avx2.s` computes four `E` products before the reductions, the even and odd lanes apart. -/
theorem e4_lane_mul_split_avx2 : E4LaneMulSplit Code.X64.e4MulSplitAvx2 e4LaneMulSplitWrites := by
  intro _ x y s h0 h1 h2 h5 h6 h7
  simp only [ymm] at h0 h1 h2 h5 h6 h7
  simp only [Runs, Code.X64.e4MulSplitAvx2]
  repeat field_step
  refine wp_nil ⟨?_, ?_, ?_, ?_, ?_, ?_, by field_keeps⟩
  all_goals
    refine eq_of_blocks2 ?_ ?_
  all_goals
    simp only [ymm, get_setAvxReg_ymm, reduceCtorEq, ite_true, ite_false, block_xor, block_clmulLanes,
      two_blocks_lo, two_blocks_hi, block_quad_lo, block_quad_hi, evens4, odds4, block_append_lo, block_append_hi,
      zip4, Function.comp_apply, h0, h1, h2, h5, h6, h7]
    field_eval []
  all_goals simp only [← q2_xor, q2_high_low, clmul_xor_left, clmul_xor_right, clmul_bits, unreducedE]
  all_goals field_cancel

-- Opaque `clmulK` keeps `field_cancel`'s `ac_nf` from unfolding the carry-less products, which recurses too deep.
attribute [local irreducible] clmulK in
/-- `e4_mul_sum_avx2.s` adds four `E` products, unreduced, by block. -/
theorem e4_lane_mul_sum_avx2 : E4LaneMulSum Code.X64.e4MulSumAvx2 e4LaneMulSumWrites := by
  intro _ x y s h0 h1 h2 h5 h6 h7
  simp only [ymm] at h0 h1 h2 h5 h6 h7
  simp only [Runs, Code.X64.e4MulSumAvx2]
  repeat field_step
  refine wp_nil ⟨?_, ?_, ?_, by field_keeps⟩
  all_goals
    refine eq_of_blocks2 ?_ ?_
  all_goals
    simp only [ymm, get_setAvxReg_ymm, reduceCtorEq, ite_true, ite_false, block_xor, block_clmulLanes,
      two_blocks_lo, two_blocks_hi, block_quad_lo, block_quad_hi, evens4, odds4, block_append_lo, block_append_hi,
      zip4, Function.comp_apply, h0, h1, h2, h5, h6, h7]
    field_eval []
  all_goals simp only [← q2_xor, q2_high_low, clmul_xor_left, clmul_xor_right, clmul_bits, unreducedE]
  all_goals field_cancel

/-- The reduction through the spill table, in the order the AVX2 lane reduction adds its terms. -/
theorem spill_fold_eq_reduceBV_reduce (hi lo : BitVec 64) :
    (hi ^^^ hi <<< 1) <<< 3 ^^^ (lo ^^^ (hi ^^^ hi <<< 1) ^^^ (spill.lane 8 (hi >>> 60).toNat).setWidth 64) =
      reduceBV hi lo := by
  rw [← spill_fold_eq_reduceBV]
  ac_rfl

/-- Lane `0` of `reduce4 e o` reduces block `0` of `e`. -/
theorem reduce4_zero (e o : BitVec 256) : reduce4 e o 0 = reduceK (e.lane 128 0) := rfl

/-- Lane `1` of `reduce4 e o` reduces block `0` of `o`. -/
theorem reduce4_one (e o : BitVec 256) : reduce4 e o 1 = reduceK (o.lane 128 0) := rfl

/-- Lane `2` of `reduce4 e o` reduces block `1` of `e`. -/
theorem reduce4_two (e o : BitVec 256) : reduce4 e o 2 = reduceK (e.lane 128 1) := rfl

/-- Lane `3` of `reduce4 e o` reduces block `1` of `o`. -/
theorem reduce4_three (e o : BitVec 256) : reduce4 e o 3 = reduceK (o.lane 128 1) := rfl

/-- `mixed4_reduce_avx2.s` reduces each lane of the accumulators. -/
theorem mixed4_reduce_avx2 : Mixed4Reduce Code.X64.mixed4ReduceAvx2 mixed4ReduceWrites := by
  intro _ e0 e1 e2 o0 o1 o2 s h8 h9 h10 h11 h12 h13 h4
  simp only [ymm] at h8 h9 h10 h11 h12 h13 h4
  simp only [Runs, Code.X64.mixed4ReduceAvx2]
  repeat field_step
  refine wp_nil ⟨eq_of_blocks2 ?_ ?_, eq_of_blocks2 ?_ ?_, eq_of_blocks2 ?_ ?_, by field_keeps⟩
  all_goals
    simp only [ymm, get_setAvxReg_ymm, reduceCtorEq, ite_true, ite_false, block_xor, block_unpackQwords,
      block_mapLanes, block_shuffleBytes, block_addLanes, two_blocks_lo, two_blocks_hi, block_spill4, block_quad_lo,
      block_quad_hi, reduce4_zero, reduce4_one, reduce4_two, reduce4_three, h8, h9, h10, h11, h12, h13, h4]
    simp only [block_eq_q2]
    field_eval []
    simp only [addLanes_q2]
    simp only [add_self_eq_shiftLeft, q2_xor, mapLanes_q2]
    simp only [spill_fold_eq_reduceBV_reduce, bits_reduceK, high_q2, low_q2]

/-- Reducing the even and the odd lanes of `f` reduces `f` lane by lane. -/
theorem reduce4_evens4_odds4 (f : Fin 4 → BitVec 128) : reduce4 (evens4 f) (odds4 f) = reduceK ∘ f := by
  funext ⟨i, hi⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact (reduce4_zero _ _).trans (congrArg reduceK (block_append_lo _ _))
  · exact (reduce4_one _ _).trans (congrArg reduceK (block_append_lo _ _))
  · exact (reduce4_two _ _).trans (congrArg reduceK (block_append_hi _ _))
  · exact (reduce4_three _ _).trans (congrArg reduceK (block_append_hi _ _))

/-- `e4LaneMulAvx2` computes four `E` products, lane by lane. -/
theorem e4_lane_mul_avx2 : E4LaneMul Code.X64.e4LaneMulAvx2 e4LaneMulWrites := by
  intro _ x y s h0 h1 h2 h5 h6 h7 h4
  simp only [Runs, Code.X64.e4LaneMulAvx2]
  refine wp_runs (e4_lane_mul_split_avx2 x y s h0 h1 h2 h5 h6 h7) fun s1 ⟨d8, d9, d10, d11, d12, d13, f1⟩ => ?_
  have h4' : ymm s1 .mm4 = spill4 := by
    simp only [ymm, RegZmms.get, AvxReg.base, f1.2.2.2.2 .mm4 (by simp)]
    exact h4
  refine Program.wp_mono (fun s2 ⟨r0, r1, r2, f2⟩ => ⟨?_, ?_, ?_, Keeps.trans f1 f2 (by decide) (by decide)⟩)
    (fun _ _ h => h) (mixed4_reduce_avx2 _ _ _ _ _ _ s1 d8 d9 d10 d11 d12 d13 h4')
  all_goals
    first | rw [r0] | rw [r1] | rw [r2]
    rw [reduce4_evens4_odds4]
    refine congrArg quad (funext fun j => ?_)
    simp only [zip4, reduceK_unreducedE, Function.comp_apply, mul4, E.limb, ite_true, ite_false, Fin.reduceEq]

/-- The sum of the two blocks. -/
theorem blockSum2_def (v : BitVec 256) : blockSum2 v = v.lane 128 1 ^^^ v.lane 128 0 := rfl

/-- The xmm register is block `0` of its ymm register. -/
theorem xmm_eq_ymm_lane (z : RegZmms) (r : RegMm) : z.get (.xmm r) = (z.get (.ymm r)).lane 128 0 := by
  rw [ymm_lane _ _ 0 (by decide)]
  simp [RegZmms.get, AvxReg.base, BitVec.take, BitVec.lane]

/-- `sum4_reduce_avx2.s` adds the blocks of a sum and reduces it to one `E`. -/
theorem sum4_reduce_avx2 : Sum4Reduce Code.X64.sum4ReduceAvx2 sum4ReduceWrites := by
  intro _ v0 v1 v2 s h8 h9 h10 h4
  simp only [ymm] at h8 h9 h10 h4
  have h4x : s.zmms.get (.xmm .mm4) = spill := by rw [xmm_eq_ymm_lane, h4, block_spill4 0 (by decide)]
  have h8x : s.zmms.get (.xmm .mm8) = v0.lane 128 0 := by rw [xmm_eq_ymm_lane, h8]
  have h9x : s.zmms.get (.xmm .mm9) = v1.lane 128 0 := by rw [xmm_eq_ymm_lane, h9]
  have h10x : s.zmms.get (.xmm .mm10) = v2.lane 128 0 := by rw [xmm_eq_ymm_lane, h10]
  simp only [Runs, Code.X64.sum4ReduceAvx2]
  repeat field_step
  refine wp_nil ⟨?_, ?_, by field_keeps⟩
  all_goals
    simp only [xmm, get_setAvxReg, get_xmm_setAvxReg_ymm, reduceCtorEq, ite_true, ite_false,
      BitVec.reduceExtractLsb', permuteBlocks_swap, h8, h9, h10, h4x, h8x, h9x, h10x, blockSum2_def, pair_eq_q2]
    simp only [block_eq_q2, q2_xor]
    field_eval []
    repeat rw [spill_fold_eq_reduceBV]
    simp only [bits_reduceK, high_q2, low_q2]

end FieldAsm.X64
