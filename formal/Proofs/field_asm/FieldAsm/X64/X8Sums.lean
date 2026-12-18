module

public import FieldAsm.X64.Run
public import FieldAsm.X64.Blocks

/-!
# The eight-lane sums of products

`e8_mul_sum_avx512.s` and `mixed8_add_avx512.s` add products to accumulators before the reductions of `K`.

`mixed8_mul_avx512.s` and `e8_mul_unreduced_avx512.s` compute the same products, lane by lane, without accumulating.

`sum8_reduce_avx512.s` adds an accumulator's four blocks and reduces, and `mixed8_reduce_avx512.s` reduces each lane.

Each proof goes block by block: an accumulator's block is a 128-bit value, as two quadwords.

The last two theorems say what a sum and its reduction compute together.
-/

@[expose] public section

namespace FieldAsm.X64

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.X64

-- Opaque `clmulK` keeps `field_cancel`'s `ac_nf` from unfolding the carry-less products, which recurses too deep.
attribute [local irreducible] clmulK in
/-- `e8_mul_sum_avx512.s` adds eight `E` products, unreduced, by block. -/
theorem e8_mul_sum_avx512 : E8MulSum Code.X64.e8MulSumAvx512 e8MulSumWrites := by
  intro _ x y s h0 h1 h2 h5 h6 h7
  simp only [zmm] at h0 h1 h2 h5 h6 h7
  simp only [Runs, Code.X64.e8MulSumAvx512]
  repeat field_step
  refine wp_nil ⟨?_, ?_, ?_, by field_keeps⟩
  all_goals
    apply eq_of_blocks
    intro j
    simp only [zmm, get_setAvxReg_zmm, reduceCtorEq, ite_true, ite_false, BitVec.reduceExtractLsb', AvxWidth.bits,
      block_xor, block_clmulLanes, ternaryLogic_xor3, j.isLt, block_plane, block_evens, block_odds, zip8,
      Function.comp_apply, h0, h1, h2, h5, h6, h7]
    field_eval []
  all_goals
    simp only [← q2_xor, q2_high_low, clmul_xor_left, clmul_xor_right, clmul_bits, unreducedE]
    field_cancel

/-- `mixed8_add_avx512.s` adds eight `E` by `K` products, unreduced, to the accumulators. -/
theorem mixed8_add_avx512 : Mixed8Add Code.X64.mixed8AddAvx512 mixed8AddWrites := by
  intro _ c k e0 e1 e2 o0 o1 o2 s h0 h1 h2 h3 h8 h9 h10 h11 h12 h13
  simp only [zmm] at h0 h1 h2 h3 h8 h9 h10 h11 h12 h13
  simp only [Runs, Code.X64.mixed8AddAvx512]
  repeat field_step
  refine wp_nil ⟨?_, ?_, ?_, ?_, ?_, ?_, by field_keeps⟩
  all_goals
    apply eq_of_blocks
    intro j
    simp only [zmm, get_setAvxReg_zmm, reduceCtorEq, ite_true, ite_false, BitVec.reduceExtractLsb', AvxWidth.bits,
      block_xor, block_clmulLanes, j.isLt, block_plane, block_evens, block_odds, zip8, Function.comp_apply, h0, h1,
      h2, h3, h8, h9, h10, h11, h12, h13]
    field_eval []
    simp only [q2_high_low, clmul_bits]

/-- `mixed8_mul_avx512.s` computes eight `E` by `K` products, unreduced. -/
theorem mixed8_mul_avx512 : Mixed8Mul Code.X64.mixed8MulAvx512 mixed8MulWrites := by
  intro _ c k s h0 h1 h2 h3
  simp only [zmm] at h0 h1 h2 h3
  simp only [Runs, Code.X64.mixed8MulAvx512]
  repeat field_step
  refine wp_nil ⟨?_, ?_, ?_, ?_, ?_, ?_, by field_keeps⟩
  all_goals
    apply eq_of_blocks
    intro j
    simp only [zmm, get_setAvxReg_zmm, reduceCtorEq, ite_true, ite_false, BitVec.reduceExtractLsb', AvxWidth.bits,
      block_clmulLanes, j.isLt, block_plane, block_evens, block_odds, zip8, Function.comp_apply, h0, h1, h2, h3]
    field_eval []
    simp only [q2_high_low, clmul_bits]

/-- `mixed8_reduce_avx512.s` reduces each lane of the accumulators. -/
theorem mixed8_reduce_avx512 : Mixed8Reduce Code.X64.mixed8ReduceAvx512 mixed8ReduceWrites := by
  intro _ e0 e1 e2 o0 o1 o2 s h8 h9 h10 h11 h12 h13 h4
  simp only [zmm] at h8 h9 h10 h11 h12 h13 h4
  simp only [Runs, Code.X64.mixed8ReduceAvx512]
  repeat field_step
  refine wp_nil ⟨?_, ?_, ?_, by field_keeps⟩
  all_goals
    apply eq_of_blocks
    intro j
    simp only [zmm, get_setAvxReg_zmm, reduceCtorEq, ite_true, ite_false, BitVec.reduceExtractLsb', AvxWidth.bits,
      block_xor, block_unpackQwords, block_mapLanes, block_shuffleBytes, block_addLanes, ternaryLogic_xor3, j.isLt,
      block_reduce8, block_spill8, h8, h9, h10, h11, h12, h13, h4]
    simp only [block_eq_q2]
    field_eval []
    simp only [addLanes_q2]
    simp only [add_self_eq_shiftLeft, q2_xor, mapLanes_q2]
    rw [spill_fold_eq_reduceBV, spill_fold_eq_reduceBV]
    simp only [bits_reduceK, high_q2, low_q2]

-- Opaque `clmulK` keeps `field_cancel`'s `ac_nf` from unfolding the carry-less products, which recurses too deep.
attribute [local irreducible] clmulK in
/-- `e8_mul_unreduced_avx512.s` computes eight `E` products before the reductions, the even and odd lanes apart. -/
theorem e8_mul_unreduced_avx512 : E8MulUnreduced Code.X64.e8MulUnreducedAvx512 e8MulUnreducedWrites := by
  intro _ x y s h0 h1 h2 h5 h6 h7
  simp only [zmm] at h0 h1 h2 h5 h6 h7
  simp only [Runs, Code.X64.e8MulUnreducedAvx512]
  repeat field_step
  refine wp_nil ⟨?_, ?_, ?_, ?_, ?_, ?_, by field_keeps⟩
  all_goals
    apply eq_of_blocks
    intro j
    simp only [zmm, get_setAvxReg_zmm, reduceCtorEq, ite_true, ite_false, BitVec.reduceExtractLsb', AvxWidth.bits,
      block_xor, block_clmulLanes, ternaryLogic_xor3, j.isLt, block_plane, block_evens, block_odds, zip8,
      Function.comp_apply, h0, h1, h2, h5, h6, h7]
    field_eval []
  all_goals
    simp only [← q2_xor, q2_high_low, clmul_xor_left, clmul_xor_right, clmul_bits, unreducedE]
    field_cancel

/-- `sum8_reduce_avx512.s` adds the blocks of a sum and reduces it to one `E`. -/
theorem sum8_reduce_avx512 : Sum8Reduce Code.X64.sum8ReduceAvx512 sum8ReduceWrites := by
  intro _ v0 v1 v2 s h16 h17 h18 h4
  simp only [zmm] at h16 h17 h18 h4
  have h4x : s.zmms.get (.xmm .mm4) = spill := by rw [xmm_eq_lane, h4, block_spill8 0 (by decide)]
  simp only [Runs, Code.X64.sum8ReduceAvx512]
  repeat field_step
  refine wp_nil ⟨?_, ?_, by field_keeps⟩
  all_goals
    simp only [xmm, get_setAvxReg, get_xmm_setAvxReg_zmm, reduceCtorEq, ite_true, ite_false,
      BitVec.reduceExtractLsb', AvxWidth.bits, block_xor, block_shuffleBlocks, h16, h17, h18, h4x, blockSum_def,
      pair_eq_q2, show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, Nat.reduceMul, Nat.reduceShiftRight, Nat.reduceLT]
    simp only [block_eq_q2, q2_xor]
    field_eval []
    repeat rw [spill_fold_eq_reduceBV]
    simp only [bits_reduceK, high_q2, low_q2]
    ac_rfl

/-- A sum of `e8_mul_sum_avx512.s`'s results, reduced by `sum8_reduce_avx512.s`: limb `k` of the dot product. -/
theorem reduceK_blockSum_unreducedE (k : Fin 3) (x y : Fin 8 → E) :
    reduceK (blockSum (evens (zip8 (unreducedE k) x y) ^^^ odds (zip8 (unreducedE k) x y))) =
      (x 0 * y 0).limb k + (x 1 * y 1).limb k + (x 2 * y 2).limb k + (x 3 * y 3).limb k + (x 4 * y 4).limb k +
        (x 5 * y 5).limb k + (x 6 * y 6).limb k + (x 7 * y 7).limb k := by
  simp only [blockSum_evens_odds, reduceK_xor, zip8, reduceK_unreducedE]

/-- `mixed8_add_avx512.s`'s products, reduced by `mixed8_reduce_avx512.s`, add `a i * k i` to lane `i`. -/
theorem reduce8_clmulK (e o : BitVec 512) (a k : Fin 8 → K) (i : Fin 8) :
    reduce8 (e ^^^ evens (zip8 clmulK a k)) (o ^^^ odds (zip8 clmulK a k)) i = reduce8 e o i + a i * k i := by
  rw [reduce8_xor_evens_odds, zip8, reduceK_clmulK]

end FieldAsm.X64
