module

public import FieldAsm.X64.X8Sums
public import FieldAsm.X64.EInv

/-!
# The four-block products

`e4_mul_unreduced_avx512.s` computes four `E` products before the reductions of `K`, one per 128-bit block.

`e4_reduce_avx512.s` reduces them, and `e4MulAvx512` runs the two in turn.
-/

@[expose] public section

namespace FieldAsm.X64

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.X64

/-- Block `j` of `blocks4 f` is `f j`. -/
theorem block_blocks4 (f : Fin 4 → BitVec 128) (j : Fin 4) : (blocks4 f).lane 128 j = f j := by
  obtain ⟨j, hj⟩ := j
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    simp only [blocks4, BitVec.lane] <;> (repeat rw [BitVec.extractLsb'_append_eq_of_le (by decide)]) <;>
    first | exact BitVec.extractLsb'_append_eq_right | simp

/-- The low quadword of block `j`. -/
theorem low_block {w : Nat} (v : BitVec w) (j : Nat) : low (v.lane 128 j) = v.extractLsb' (128 * j) 64 := by
  ext i hi
  simp [low, BitVec.lane, show i < 128 by omega]

/-- Quadword `j` of `lows v` is the low quadword of block `j`. -/
theorem lows_quadword (v : BitVec 512) (j : Fin 4) : (lows v).extractLsb' (64 * j) 64 = low (v.lane 128 j) := by
  obtain ⟨j, hj⟩ := j
  rw [low_block]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    simp only [lows] <;> (repeat rw [BitVec.extractLsb'_append_eq_of_le (by decide)]) <;>
    first | exact BitVec.extractLsb'_append_eq_right | simp

/-- Quadword `j` of `quad f` is `f j`. -/
theorem quad_quadword (f : Fin 4 → K) (j : Fin 4) : (quad f).extractLsb' (64 * j) 64 = bits (f j) := by
  obtain ⟨j, hj⟩ := j
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    simp only [quad] <;> (repeat rw [BitVec.extractLsb'_append_eq_of_le (by decide)]) <;>
    first | exact BitVec.extractLsb'_append_eq_right | simp

/-- `lows v = quad f` puts `f j` in the low quadword of block `j`. -/
theorem low_block_of_lows {v : BitVec 512} {f : Fin 4 → K} (h : lows v = quad f) (j : Fin 4) :
    low (v.lane 128 j) = bits (f j) := by
  rw [← lows_quadword, h, quad_quadword]

/-- `lows v = quad f` when the low quadword of each block `j` holds `f j`. -/
theorem lows_eq_quad {v : BitVec 512} {f : Fin 4 → K} (h : ∀ j : Fin 4, low (v.lane 128 j) = bits (f j)) :
    lows v = quad f := by
  have h' (j : Fin 4) := (low_block v j).symm.trans (h j)
  simp only [lows, quad]
  rw [← h' 0, ← h' 1, ← h' 2, ← h' 3]
  rfl

/-- A 512-bit value whose blocks' low quadwords hold `f`: each block is `f j` under some high quadword. -/
theorem exists_blocks {v : BitVec 512} {f : Fin 4 → K} (h : lows v = quad f) :
    ∃ u : Fin 4 → BitVec 64, ∀ j : Fin 4, v.lane 128 j = q2 (u j) (bits (f j)) :=
  ⟨fun j => high (v.lane 128 j), fun j => by rw [← low_block_of_lows h j, q2_high_low]⟩

-- Opaque `clmulK` keeps `field_cancel`'s `ac_nf` from unfolding the carry-less products, which recurses too deep.
attribute [local irreducible] clmulK in
/-- `e4_mul_unreduced_avx512.s` computes four `E` products before the reductions of `K`, one per block. -/
theorem e4_mul_unreduced_avx512 : E4MulUnreduced Code.X64.e4MulUnreducedAvx512 e4MulUnreducedWrites := by
  intro _ x y s h0 h1 h2 h5 h6 h7
  obtain ⟨u0, h0⟩ := exists_blocks h0
  obtain ⟨u1, h1⟩ := exists_blocks h1
  obtain ⟨u2, h2⟩ := exists_blocks h2
  obtain ⟨u5, h5⟩ := exists_blocks h5
  obtain ⟨u6, h6⟩ := exists_blocks h6
  obtain ⟨u7, h7⟩ := exists_blocks h7
  simp only [zmm] at h0 h1 h2 h5 h6 h7
  simp only [Runs, Code.X64.e4MulUnreducedAvx512]
  repeat field_step
  refine wp_nil ⟨?_, ?_, ?_, by field_keeps⟩
  all_goals
    apply eq_of_blocks
    intro j
    simp only [zmm, get_setAvxReg_zmm, reduceCtorEq, ite_true, ite_false, BitVec.reduceExtractLsb', AvxWidth.bits,
      block_xor, block_clmulLanes, ternaryLogic_xor3, j.isLt, block_blocks4, zip4, Function.comp_apply, h0, h1, h2,
      h5, h6, h7]
    field_eval []
  all_goals simp only [← q2_xor, q2_high_low, clmul_xor_left, clmul_xor_right, clmul_bits, unreducedE]
  all_goals field_cancel

/-- Block `j` of `blocks4 f` as two quadwords. -/
theorem block_blocks4_q2 (f : Fin 4 → BitVec 128) (j : Fin 4) :
    (blocks4 f).lane 128 j = q2 (high (f j)) (low (f j)) := by
  rw [block_blocks4, q2_high_low]

/-- `K`'s reductions of two 128-bit coefficients, as one pair. -/
private def reducePair (a b : BitVec 128) : BitVec 128 := pair (reduceK a) (reduceK b)

/-- `K`'s reductions of four `E` values in `zmm8` to `zmm10`, with `zmm4` the spill table, into `zmm0` and `zmm1`. -/
private def E4Reduce (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (v0 v1 v2 : Fin 4 → BitVec 128) (s : MachineData),
    zmm s .mm8 = blocks4 v0 → zmm s .mm9 = blocks4 v1 → zmm s .mm10 = blocks4 v2 → zmm s .mm4 = spill8 →
    Runs code s fun s' ↦
      zmm s' .mm0 = blocks4 (zip4 reducePair v0 v1) ∧ lows (zmm s' .mm1) = quad (reduceK ∘ v2) ∧ Keeps writes s s'

/-- The registers the reduction writes. -/
private abbrev e4ReduceWrites : List RegMm := [.mm0, .mm1, .mm11, .mm12, .mm14, .mm15, .mm17, .mm18, .mm20]

/-- `e4_reduce_avx512.s` reduces four `E` values' coefficients, one value per block. -/
private theorem e4_reduce_avx512 : E4Reduce Code.X64.e4ReduceAvx512 e4ReduceWrites := by
  intro _ v0 v1 v2 s h8 h9 h10 h4
  simp only [zmm] at h8 h9 h10 h4
  simp only [Runs, Code.X64.e4ReduceAvx512]
  repeat field_step
  refine wp_nil ⟨eq_of_blocks fun j => ?_, lows_eq_quad fun j => ?_, by field_keeps⟩
  all_goals
    try rw [block_blocks4]
    simp only [zmm, get_setAvxReg_zmm, reduceCtorEq, ite_true, ite_false, BitVec.reduceExtractLsb', AvxWidth.bits,
      block_xor, block_unpackQwords, block_mapLanes, block_shuffleBytes, block_addLanes, ternaryLogic_xor3, j.isLt,
      block_spill8, h8, h9, h10, h4, block_blocks4_q2, zip4, reducePair, Function.comp_apply]
    field_eval []
    simp only [addLanes_q2]
    simp only [add_self_eq_shiftLeft, q2_xor, mapLanes_q2]
    simp only [spill_fold_eq_reduceBV, pair_eq_q2, bits_reduceK, low_q2]

/-- `e4MulAvx512` computes four `E` products, one per block. -/
theorem e4_mul_avx512 : E4Mul Code.X64.e4MulAvx512 e4MulWrites := by
  intro _ x y s h0 h1 h2 h5 h6 h7 h4
  simp only [Runs, Code.X64.e4MulAvx512]
  refine wp_runs (e4_mul_unreduced_avx512 x y s h0 h1 h2 h5 h6 h7) fun s1 ⟨d0, d1, d2, f1⟩ => ?_
  have h4' : zmm s1 .mm4 = spill8 := by
    simp only [zmm, RegZmms.get, AvxReg.base, f1.2.2.2.2 .mm4 (by simp)]
    exact h4
  refine Program.wp_mono (fun s2 ⟨r0, r1, f2⟩ => ⟨?_, ?_, Keeps.trans f1 f2 (by decide) (by decide)⟩)
    (fun _ _ h => h) (e4_reduce_avx512 _ _ _ s1 d0 d1 d2 h4')
  · rw [r0]
    refine congrArg blocks4 (funext fun j => ?_)
    simp only [zip4, reducePair, reduceK_unreducedE, Function.comp_apply, mul4, pair01, E.limb, ite_true, ite_false,
      Fin.reduceEq]
  · rw [r1]
    refine congrArg quad (funext fun j => ?_)
    simp only [zip4, reduceK_unreducedE, Function.comp_apply, mul4, E.limb, ite_false, Fin.reduceEq]

end FieldAsm.X64
