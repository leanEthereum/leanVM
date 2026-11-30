module

public import X86.Pilot.LayerMulAdd
public import X86.Pilot.XmulXAt
public import X86.Pilot.GPow
public import X86.Pilot.ClmulLow
public import LeanVM.Prover.Fast.Arith

/-!
# Products in `K` and `E`: the x86 models are `formal/`'s

The x86 proofs state the binary's field arithmetic on words, with Kraken's carry-less product `BitVec.clmul`:
`gf2_64::reduce` (`ReduceMap.red64`), the product in `K` (`XmulXAt.mulF64`), and the Karatsuba product in `E`
(`MulUnreduced.kar`, reduced coefficient by coefficient: `LayerMulAdd.mulE`). Here each is `formal/`'s:

* `clmul_eq`: Kraken's carry-less product is CompPoly's `carryLessMul`, the factors swapped, and `clmul_low`'s value
  its low half (`clr_eq_lowHalf`);
* `red64_eq`, `red64_eq_reduce`: the reduction is `fast_fields`' `reduceWords`, hence CompPoly's `BF64.reduce`;
* `mulF64_eq`, `mulF64_eq_mulW`: the product in `K` is `K`'s (`BF64.mul`), and `lean_vm`'s word product `mulW`;
* `mulE_zero`, `mulE_one`, `mulE_eq`: the two coefficients of the product in `E` are those of `lean_vm`'s word
  product `W2.mul`, hence of `E`'s product (`mulE_toE`).

The products in `K` go to `CompPoly`'s quotient `BF64.toQuot` and compare there as polynomials (`toQuot_reduce`).
-/

@[expose] public section

namespace X86Bridge.Field

open Polynomial BinaryField
open LeanVM.Parameters LeanVM.Prover.Fast
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.XmulXAt (mulF64)
open X86.Pilot.MulUnreduced (kar karD0 karD1)
open X86.Pilot.LayerMulAdd (mulE)

/-! ## The carry-less product -/

/-- **Kraken's carry-less product is CompPoly's**, the factors swapped (the fold runs over `b`'s bits). -/
theorem clmul_eq (a b : BitVec 64) : BitVec.clmul a b = carryLessMul (w := 128) b a := by
  have key : ∀ k i (acc : BitVec 128), i + k = 64 →
      (List.range' i k).foldl (fun acc i => if b.getLsbD i then acc ^^^ (a.setWidth 128 <<< i) else acc) acc =
        BF64.foldlFrom 64 (fun acc (j : Fin 64) =>
          if b.getLsbD j then acc ^^^ (zeroExtendTo (w := 128) a <<< (j : ℕ)) else acc) acc i := by
    intro k
    induction k with
    | zero =>
      intro i acc h
      rw [show i = 64 by omega, BF64.foldlFrom_self]
      rfl
    | succ k ih =>
      intro i acc h
      rw [List.range'_succ, List.foldl_cons, BF64.foldlFrom_lt _ _ (show i < 64 by omega), ih (i + 1) _ (by omega)]
      rfl
  rw [BitVec.clmul, carryLessMul, BF64.foldl_eq_foldlFrom, List.range_eq_range', key 64 0 _ rfl]
  rfl

/-- The carry-less product's polynomial is the product of the factors'. -/
theorem toPoly_clmul (a b : BitVec 64) : toPoly (BitVec.clmul a b) = toPoly a * toPoly b := by
  rw [clmul_eq, toPoly_carryLessMul _ _ (by omega), mul_comm]

/-- The carry-less product's top bit is clear, so a shift by one keeps every bit. -/
theorem toPoly_clmul_shl1 (a b : BitVec 64) : toPoly (BitVec.clmul a b <<< 1) = toPoly (BitVec.clmul a b) * X := by
  have hmsb : (BitVec.clmul a b).msb = false := by
    rw [BitVec.msb_eq_getLsbD_last]
    exact X86.Pilot.GPow.clmul_127 a b
  have h2 := BitVec.msb_eq_false_iff_two_mul_lt.mp hmsb
  rw [show (2 : ℕ) ^ 128 = 2 ^ 127 * 2 by norm_num] at h2
  rw [toPoly_shiftLeft_no_overflow (d := 127) _ (by omega) (by omega), pow_one]

/-- **`verifier::field::clmul_low` is the low half of CompPoly's carry-less product.** -/
theorem clr_eq_lowHalf (a b : BitVec 64) : X86.Pilot.ClmulLow.clr a b = BF64.lowHalf (carryLessMul (w := 128) b a) := by
  rw [X86.Pilot.ClmulLow.clr_eq, clmul_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [BF64.lowHalf, hk]

/-! ## The reduction -/

theorem shl1 (x : UInt64) : (x <<< 1).toBitVec = x.toBitVec <<< 1 := by
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq']; rfl
theorem shl3 (x : UInt64) : (x <<< 3).toBitVec = x.toBitVec <<< 3 := by
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq']; rfl
theorem shl4 (x : UInt64) : (x <<< 4).toBitVec = x.toBitVec <<< 4 := by
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq']; rfl
theorem shr60 (x : UInt64) : (x >>> 60).toBitVec = x.toBitVec >>> 60 := by
  rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq']; rfl
theorem shr61 (x : UInt64) : (x >>> 61).toBitVec = x.toBitVec >>> 61 := by
  rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq']; rfl
theorem shr63 (x : UInt64) : (x >>> 63).toBitVec = x.toBitVec >>> 63 := by
  rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq']; rfl

/-- **`gf2_64::reduce` is `fast_fields`' `reduceWords`.** -/
theorem red64_eq (lo hi : BitVec 64) :
    red64 lo hi = (BF64.reduceWords (UInt64.ofBitVec hi) (UInt64.ofBitVec lo)).toBitVec := by
  simp only [BF64.reduceWords, BF64.tailLow, BF64.tailHigh, UInt64.toBitVec_xor, shl1, shl3, shl4, shr60, shr61,
    shr63, red64, BitVec.shiftLeft_xor_distrib]
  ac_rfl

/-- **`gf2_64::reduce` is CompPoly's `BF64.reduce`** of the 128-bit value `hi:lo`. -/
theorem red64_eq_reduce (lo hi : BitVec 64) : red64 lo hi = BF64.reduce (hi ++ lo) := by
  rw [red64_eq, BF64.reduceWords_eq]
  rfl

/-- A 128-bit value is its two halves. -/
theorem halves (x : BitVec 128) : x.extractLsb' 64 64 ++ x.extractLsb' 0 64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_append]
  by_cases h : k < 64
  · simp [h]
  · simp only [h, ↓reduceIte, BitVec.getLsbD_extractLsb']
    rw [decide_eq_true (by omega), Bool.true_and, show 64 + (k - 64) = k by omega]

/-- The reduction of a 128-bit value's halves. -/
theorem red64_halves (x : BitVec 128) : red64 (x.extractLsb' 0 64) (x.extractLsb' 64 64) = BF64.reduce x := by
  rw [red64_eq_reduce, halves]

/-- `toQuot` of a reduced value is the class of its polynomial. -/
theorem toQuot_reduce (x : BitVec 128) :
    BF64.toQuot (BF64.ofBitVec (BF64.reduce x)) = AdjoinRoot.mk BF64.basePoly (toPoly x) := by
  show AdjoinRoot.mk BF64.basePoly (toPoly (BF64.reduce x)) = _
  rw [BF64.toPoly_reduce, AdjoinRoot.mk_eq_mk]
  exact ⟨-(toPoly x / BF64.basePoly), by rw [EuclideanDomain.mod_eq_sub_mul_div]; ring⟩

theorem toQuot_ofBitVec (a : BitVec 64) : BF64.toQuot (BF64.ofBitVec a) = AdjoinRoot.mk BF64.basePoly (toPoly a) :=
  rfl

/-! ## The product in `K` -/

/-- **The product in `K` is `K`'s product.** -/
theorem mulF64_eq (a b : BitVec 64) : mulF64 a b = (BF64.ofBitVec a * BF64.ofBitVec b).toBitVec := by
  rw [mulF64, red64_halves, clmul_eq, mul_comm]
  rfl

/-- The product in `K`, as elements of `K`. -/
theorem kOf_mulF64 (a b : BitVec 64) : BF64.ofBitVec (mulF64 a b) = BF64.ofBitVec a * BF64.ofBitVec b := by
  rw [mulF64_eq]
  rfl

/-- **The product in `K` is `lean_vm`'s word product `mulW`.** -/
theorem mulF64_eq_mulW (a b : BitVec 64) :
    mulF64 a b = (mulW (UInt64.ofBitVec a) (UInt64.ofBitVec b)).toBitVec := by
  rw [mulF64_eq]
  exact (congrArg BF64.toBitVec (kOf_mulW (UInt64.ofBitVec a) (UInt64.ofBitVec b))).symm

/-! ## The product in `E` -/

/-- The word `x` of `K` in the quotient: `X`. -/
theorem toQuot_gW : BF64.toQuot (kOf gW) = AdjoinRoot.mk BF64.basePoly X := by
  show AdjoinRoot.mk BF64.basePoly (toPoly (2 : UInt64).toBitVec) = _
  rw [show (2 : UInt64).toBitVec = (1 <<< 1 : BitVec 64) by decide, toPoly_one_shiftLeft 1 (by omega), pow_one]

theorem toPoly_gW : toPoly gW.toBitVec = X := by
  rw [show gW.toBitVec = (1 <<< 1 : BitVec 64) by decide, toPoly_one_shiftLeft 1 (by omega), pow_one]

theorem toQuot_kOf (u : UInt64) : BF64.toQuot (kOf u) = AdjoinRoot.mk BF64.basePoly (toPoly u.toBitVec) := rfl

/-- The pair of words of `lean_vm`'s `W2` of two `BitVec 64` limbs. -/
def w2 (c0 c1 : BitVec 64) : W2 := ⟨UInt64.ofBitVec c0, UInt64.ofBitVec c1⟩

/-- **Coefficient `y^0` of the product in `E` is `W2.mul`'s.** -/
theorem mulE_zero (a0 a1 b0 b1 : BitVec 64) : mulE a0 a1 b0 b1 0 = (W2.mul (w2 a0 a1) (w2 b0 b1)).w0.toBitVec := by
  apply congrArg BF64.toBitVec (a₁ := BF64.ofBitVec (mulE a0 a1 b0 b1 0)) (a₂ := kOf (W2.mul (w2 a0 a1) (w2 b0 b1)).w0)
  apply BF64.toQuot_injective
  rw [X86.Pilot.LayerMulAdd.mulE, red64_halves, toQuot_reduce]
  simp only [W2.mul, w2, kOf_xor, kOf_mulW, BF64.toQuot_add, BF64.toQuot_mul, toQuot_kOf,
    kar, ↓reduceIte, karD0, toPoly_xor, toPoly_clmul, map_add, map_mul]

/-- **Coefficient `y^1` of the product in `E` is `W2.mul`'s.** -/
theorem mulE_one (a0 a1 b0 b1 : BitVec 64) : mulE a0 a1 b0 b1 1 = (W2.mul (w2 a0 a1) (w2 b0 b1)).w1.toBitVec := by
  apply congrArg BF64.toBitVec (a₁ := BF64.ofBitVec (mulE a0 a1 b0 b1 1)) (a₂ := kOf (W2.mul (w2 a0 a1) (w2 b0 b1)).w1)
  apply BF64.toQuot_injective
  rw [X86.Pilot.LayerMulAdd.mulE, red64_halves, toQuot_reduce]
  simp only [W2.mul, w2, kOf_xor, kOf_mulW, BF64.toQuot_add, BF64.toQuot_mul, toQuot_kOf, toPoly_gW,
    kar, Nat.one_ne_zero, ↓reduceIte, karD1, karD0, toPoly_xor,
    toPoly_clmul_shl1, toPoly_clmul, map_add, map_mul]
  ring

/-- **The product in `E` is `W2.mul`**, coefficient by coefficient. -/
theorem mulE_eq (a0 a1 b0 b1 : BitVec 64) :
    W2.mul (w2 a0 a1) (w2 b0 b1) = w2 (mulE a0 a1 b0 b1 0) (mulE a0 a1 b0 b1 1) := by
  rw [mulE_zero, mulE_one]
  rfl

/-- **The product in `E` is `E`'s product.** -/
theorem mulE_toE (a0 a1 b0 b1 : BitVec 64) :
    E.ofLimbs (BF64.ofBitVec (mulE a0 a1 b0 b1 0)) (BF64.ofBitVec (mulE a0 a1 b0 b1 1)) =
      E.ofLimbs (BF64.ofBitVec a0) (BF64.ofBitVec a1) * E.ofLimbs (BF64.ofBitVec b0) (BF64.ofBitVec b1) := by
  have h := W2.toE_mul (w2 a0 a1) (w2 b0 b1)
  rw [mulE_eq] at h
  exact h

end X86Bridge.Field

end
