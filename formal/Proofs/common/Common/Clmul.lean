module

public import Common.Clmul.Low
public import Common.FieldBridgeK

/-!
# The carry-less product by integer multiplication

`clmul a b` (`Common.Clmul.Rust`) is the carry-less product in two words: the low word by
`coeff_clmulLow`, the high word the low word of the bit-reversed operands' product reversed back,
the reversal being `Polynomial.reflect 63` (`toPoly_reverse`, `coeff_clmul_snd`), so that the pair
is CompPoly's `carryLessMul` (`toPoly_clmul`, `wide_ofBitVec_clmul`). `reduce` is the statement's `K.reduce` (`reduce_eq`), so
`kmul` is `BF64.mul` (`kmul_eq_mul`) and the statement's product of the lanes (`kmul_lane`). For Karatsuba's products in
`E`: `reduce` is linear (`reduce_xor`), and the cross terms are a product of sums less two products (`kmul_cross`).
-/

namespace NativeRustcVm.Field

open Polynomial BinaryField LeanVM.Parameters
open LeanVM.Fast.Field (wide getLsbD_wide)

public section

theorem natDegree_toPoly_le (v : BitVec 64) : (toPoly v).natDegree ≤ 63 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_toPoly, BitVec.getLsbD_of_ge v n (by omega)]
  rfl

/-- Bit reversal is reflection. -/
theorem toPoly_reverse (v : BitVec 64) : toPoly v.reverse = reflect 63 (toPoly v) := by
  ext n
  rw [coeff_reflect, coeff_toPoly, coeff_toPoly, BitVec.getLsbD_reverse, BitVec.getMsbD]
  by_cases h : n ≤ 63
  · rw [revAt_le h, show 64 - 1 - n = 63 - n by omega]
    simp [show n < 64 by omega]
  · have hr : revAt 63 n = n := revAt_eq_self_of_lt (by omega)
    rw [hr, BitVec.getLsbD_of_ge v n (by omega)]
    simp [show ¬ n < 64 by omega]

/-- **The high word** of `clmul` is the high half of the carry-less product. -/
theorem coeff_clmul_snd (a b : BitVec 64) (j : ℕ) :
    (toPoly (clmul a b).2).coeff j = (toPoly a * toPoly b).coeff (64 + j) := by
  have ha := natDegree_toPoly_le a
  have hb := natDegree_toPoly_le b
  rw [coeff_toPoly]
  simp only [clmul]
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_reverse, BitVec.getMsbD]
  by_cases hj : j ≤ 62
  · simp only [show 1 + j < 64 by omega, decide_true, Bool.true_and,
      show 64 - 1 - (1 + j) = 62 - j by omega]
    rw [coeff_clmulLow _ _ (by omega), toPoly_reverse, toPoly_reverse, ← reflect_mul _ _ ha hb,
      coeff_reflect, revAt_le (by omega)]
    congr 1
    omega
  · have : ¬ 1 + j < 64 := by omega
    simp only [this, decide_false, Bool.false_and]
    rw [coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))]
    rfl

/-- **`clmul` is the carry-less product**, `hi·x^64 + lo`. -/
theorem toPoly_clmul (a b : BitVec 64) :
    toPoly (clmul a b).2 * X ^ 64 + toPoly (clmul a b).1 = toPoly a * toPoly b := by
  ext k
  rw [coeff_add, coeff_mul_X_pow', coeff_toPoly (clmul a b).1]
  by_cases hk : k < 64
  · rw [ite_eq_right (by omega), zero_add]
    exact coeff_clmulLow a b hk
  · rw [ite_eq_left (by omega), coeff_clmul_snd, BitVec.getLsbD_of_ge _ k (by omega), zb_false,
      add_zero, show 64 + (k - 64) = k by omega]
/-- The polynomial of a pair of words, `hi·x^64 + lo`. -/
theorem toPoly_wide (hi lo : UInt64) :
    toPoly (wide hi lo) = toPoly hi.toBitVec * X ^ 64 + toPoly lo.toBitVec := by
  have hh : BF64.highHalf (wide hi lo) = hi.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp [BF64.highHalf, getLsbD_wide, hk]
  have hl : BF64.lowHalf (wide hi lo) = lo.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp [BF64.lowHalf, getLsbD_wide, hk]
  rw [BF64.toPoly_halves, hh, hl]

/-- The pair `clmul` gives is CompPoly's `carryLessMul`. -/
theorem wide_ofBitVec_clmul (a b : BitVec 64) :
    wide (UInt64.ofBitVec (clmul a b).2) (UInt64.ofBitVec (clmul a b).1) =
      carryLessMul (w := 128) a b := by
  apply BF64.bitVec_toPoly_injective
  rw [toPoly_carryLessMul _ _ (by norm_num), ← toPoly_clmul, toPoly_wide]

/-- **`reduce` is the statement's `K.reduce`.** -/
theorem reduce_eq (lo hi : BitVec 64) :
    reduce lo hi = (K.reduce (UInt64.ofBitVec hi) (UInt64.ofBitVec lo)).toBitVec := by
  simp only [reduce, K.reduce, K.tailLow, K.tailHigh, UInt64.toBitVec_xor,
    UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight]
  simp [BitVec.shiftLeft_xor_distrib]
  ac_rfl

/-- **`reduce` gives the element the pair stands for** in `GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)`. -/
theorem toQuot_reduce (lo hi : BitVec 64) :
    BF64.toQuot (BF64.ofBitVec (reduce lo hi)) =
      AdjoinRoot.mk BF64.basePoly (toPoly hi * X ^ 64 + toPoly lo) := by
  rw [reduce_eq, BF64.reduce_wide, BF64.toQuot, BF64.toPolyBF64, BF64.toBitVec_ofBitVec,
    BF64.toPoly_reduce, toPoly_wide, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec,
    AdjoinRoot.mk_eq_mk]
  refine ⟨-((toPoly hi * X ^ 64 + toPoly lo) / BF64.basePoly), ?_⟩
  rw [EuclideanDomain.mod_eq_sub_mul_div]
  ring

/-- The product in the quotient. -/
theorem toQuot_kmul (a b : BitVec 64) :
    BF64.toQuot (BF64.ofBitVec (kmul a b)) =
      AdjoinRoot.mk BF64.basePoly (toPoly a) * AdjoinRoot.mk BF64.basePoly (toPoly b) := by
  rw [kmul, toQuot_reduce, toPoly_clmul, map_mul]

/-- `kmul` is `BF64.mul`. -/
theorem kmul_eq_mul (a b : BitVec 64) :
    kmul a b = (BF64.mul (BF64.ofBitVec a) (BF64.ofBitVec b)).toBitVec := by
  rw [kmul, reduce_eq, BF64.reduce_wide, wide_ofBitVec_clmul]
  rfl

/-- **`kmul` is the statement's product** of the lanes. -/
theorem kmul_lane (a b : K) : kmul a.lane.toBitVec b.lane.toBitVec = (a * b).lane.toBitVec := by
  rw [kmul_eq_mul]
  exact (congrArg BF64.toBitVec (K.toBF_mul a b)).symm

/-- `reduce` is linear. -/
theorem reduce_xor (a b c d : BitVec 64) :
    reduce (a ^^^ c) (b ^^^ d) = reduce a b ^^^ reduce c d := by
  simp only [reduce, BitVec.shiftLeft_xor_distrib, BitVec.ushiftRight_xor_distrib]
  ac_rfl

theorem reduce_clmul (a b : BitVec 64) : reduce (clmul a b).1 (clmul a b).2 = kmul a b := rfl

/-- **Karatsuba's cross terms**: `(a + c)(b + d) - ab - cd = ad + cb`. -/
theorem kmul_cross (a c b d : BitVec 64) :
    kmul (a ^^^ c) (b ^^^ d) ^^^ kmul a b ^^^ kmul c d = kmul a d ^^^ kmul c b := by
  have hx (x y : BitVec 64) : BF64.toQuot (BF64.ofBitVec (x ^^^ y)) =
      BF64.toQuot (BF64.ofBitVec x) + BF64.toQuot (BF64.ofBitVec y) :=
    BF64.toQuot_add _ _
  suffices BF64.toQuot (BF64.ofBitVec (kmul (a ^^^ c) (b ^^^ d) ^^^ kmul a b ^^^ kmul c d)) =
      BF64.toQuot (BF64.ofBitVec (kmul a d ^^^ kmul c b)) from
    congrArg BF64.toBitVec (BF64.toQuot_injective this)
  simp only [hx, toQuot_kmul, toPoly_xor, ← map_mul, ← map_add]
  apply congrArg (AdjoinRoot.mk BF64.basePoly)
  have two_zero (p : (ZMod 2)[X]) : p + p = 0 := by
    rw [← two_mul]
    exact ZMod2Poly.two_mul p
  linear_combination two_zero (toPoly a * toPoly b) + two_zero (toPoly c * toPoly d)

end

end NativeRustcVm.Field
