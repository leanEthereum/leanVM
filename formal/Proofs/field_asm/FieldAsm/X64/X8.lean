module

public import FieldAsm.X64.Run
public import FieldAsm.X64.Blocks

/-!
# The eight-lane products

`e8_mul_avx512.s` and `k8_mul_avx512.s` compute eight `E` or `K` products, lane by lane.

Block `j` of each result is the scalar product's computation on lanes `2j` and `2j + 1`.
-/

@[expose] public section

namespace FieldAsm.X64

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.X64

/-- Evaluates block `j` of the registers a run of `field_step` left, from the inputs `hs`, up to the reductions. -/
scoped macro "field_block" " [" hs:ident,* "]" : tactic => `(tactic| (
  apply eq_plane
  intro j
  simp only [zmm, get_setAvxReg_zmm, reduceCtorEq, ite_true, ite_false, BitVec.reduceExtractLsb', AvxWidth.bits,
    block_xor, block_clmulLanes, block_unpackQwords, block_mapLanes, block_shuffleBytes, block_addLanes,
    ternaryLogic_xor3, j.isLt, block_plane, block_spill8, Function.comp_apply, mul8, $[$hs:ident],*]
  field_eval []
  simp only [addLanes_q2]
  simp only [add_self_eq_shiftLeft, q2_xor, mapLanes_q2]
  rw [spill_fold_eq_reduceBV, spill_fold_eq_reduceBV]
  refine congr (congrArg q2 ?_) ?_
  all_goals simp only [bits]))

/-- `e8_mul_avx512.s` computes eight `E` products. -/
theorem e8_mul_avx512 : E8Mul Code.X64.e8MulAvx512 e8MulWrites := by
  intro _ x y s h0 h1 h2 h5 h6 h7 h4
  simp only [zmm] at h0 h1 h2 h5 h6 h7 h4
  simp only [Runs, Code.X64.e8MulAvx512]
  repeat field_step
  refine wp_nil ⟨?_, ?_, ?_, by field_keeps⟩
  · field_block [h0, h1, h2, h5, h6, h7, h4]
    all_goals field_limb mul_c0
  · field_block [h0, h1, h2, h5, h6, h7, h4]
    all_goals field_limb mul_c1
  · field_block [h0, h1, h2, h5, h6, h7, h4]
    all_goals field_limb mul_c2

/-- `k8_mul_avx512.s` computes eight `K` products. -/
theorem k8_mul_avx512 : K8Mul Code.X64.k8MulAvx512 k8MulWrites := by
  intro _ a b s h0 h1 h4
  simp only [zmm] at h0 h1 h4
  simp only [Runs, Code.X64.k8MulAvx512]
  repeat field_step
  refine wp_nil ⟨?_, by field_keeps⟩
  field_block [h0, h1, h4]
  all_goals exact (lane_mul _ _).symm

end FieldAsm.X64
