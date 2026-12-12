/-
  LeanVM.Parameters.MulN

  The product of `K` on its words in `ℕ`, for the kernel.
-/

module

import LeanVM.Parameters.Field
public import LeanVM.Parameters.MulNBits
import LeanVM.Parameters.MulNPoly
public import Statement.Field
public import Common.FieldLaws
import Common.FieldBridgeK

/-!
# Products of `K` on words in `ℕ`

The kernel evaluates a product of `K` bit by bit, through `BitVec` and a well-founded fold.
`mulN` is the product on the words of `K` as `ℕ`, in a few dozen operations the kernel evaluates
natively (`ofBits_mulN`): the carry-less product `clmulN` is one product of integers, each factor's
bit `i` moved to bit `8 i` (`spreadN`) so that no column of the product carries into the next, whose
column parities are then gathered back (`packN`); `reduceN` reduces it as `K.reduce` does.
Moving the bits takes a ladder of shifts and masks, each step halving the blocks (`SpreadInv`,
`PackInv`). The proof reads the integers as polynomials over `ℕ` evaluated at `256`
(`testBit_eval`), whose coefficients map to the carry-less product's over `ZMod 2`. -/

namespace LeanVM.Parameters

open Polynomial CompPoly.RabinCert.Binary

@[expose] public section

/-! ## The product -/

/-- **`clmulN` is the carry-less product.** -/
private theorem toPoly_clmulN (a b : ℕ) :
    toPoly (clmulN a b) = toPoly (a % w64) * toPoly (b % w64) := by
  have hmap : ∀ x < 2 ^ 64, (bitsPoly x).map (Nat.castRingHom (ZMod 2)) = toPoly x := by
    intro x hx
    ext q
    rw [coeff_map, coeff_bitsPoly, coeff_toPoly]
    by_cases hq : q < 64
    · by_cases hbit : x.testBit q <;> simp [hq, hbit]
    · simp [hq, Nat.testBit_lt_two_pow (i := q)
        (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]
  rw [← hmap _ (mod_w64_lt a), ← hmap _ (mod_w64_lt b), ← Polynomial.map_mul]
  ext k
  rw [coeff_toPoly, testBit_clmulN, coeff_map]
  generalize (bitsPoly (a % w64) * bitsPoly (b % w64)).coeff k = c
  rw [eq_natCast, ← ZMod.natCast_mod c 2]
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h]

theorem clmulN_lt (a b : ℕ) : clmulN a b < 2 ^ 128 :=
  Nat.lt_pow_two_of_testBit _ fun i hi ↦ by
    simp [testBit_clmulN, coeff_bitsPoly_mul_of_le _ _ (show 127 ≤ i by omega)]

/-- A vector of bits as a polynomial is the bit mask's. -/
private theorem toPoly_ofNat (w n : ℕ) :
    BinaryField.toPoly (BitVec.ofNat w n) = toPoly (n % 2 ^ w) := by
  ext k
  rw [BinaryField.toPoly_coeff, coeff_toPoly, Nat.testBit_mod_two_pow]
  by_cases hk : k < w
  · rw [dite_eq_left hk,
      show (BitVec.ofNat w n).getLsb ⟨k, hk⟩ = (BitVec.ofNat w n).getLsbD k from rfl,
      BitVec.getLsbD_ofNat]
  · rw [dite_eq_right hk]
    simp [hk]

private theorem reduce_toNat (hi lo : UInt64) :
    (K.reduce hi lo).toNat = reduceN hi.toNat lo.toNat := by
  simp [K.reduce, K.tailLow, K.tailHigh, reduceN, tailLowN, tailHighN, w64]

/-- **`mulN` is the product of `K`.** -/
theorem ofBits_mulN (a b : ℕ) : K.ofBits (mulN a b) = K.ofBits a * K.ofBits b := by
  have hr := clmulN_lt a b
  generalize hr' : clmulN a b = r at hr
  have hcl : BinaryField.carryLessMul (w := 128) (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) =
      BitVec.ofNat 128 r := by
    apply BF64.bitVec_toPoly_injective
    rw [BinaryField.toPoly_carryLessMul _ _ (by norm_num), toPoly_ofNat, toPoly_ofNat, toPoly_ofNat,
      Nat.mod_eq_of_lt hr, ← hr', toPoly_clmulN, w64_eq]
  have hw : LeanVM.Fast.Field.wide (UInt64.ofNat (r >>> 64)) (UInt64.ofNat r) =
      BitVec.ofNat 128 r := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [LeanVM.Fast.Field.wide]
    rw [BitVec.getLsbD_append, UInt64.toBitVec_ofNat', UInt64.toBitVec_ofNat', BitVec.getLsbD_ofNat,
      BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight]
    split_ifs with h
    · simp [h, hi]
    · rw [show 64 + (i - 64) = i by omega]
      simp [hi, show i - 64 < 64 by omega]
  have hhi : (UInt64.ofNat (r >>> 64)).toNat = r >>> 64 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hr)
  have hlo : (UInt64.ofNat r).toNat = r % w64 := by rw [UInt64.toNat_ofNat', w64_eq]
  apply K.toBF_injective
  rw [K.toBF_mul, K.toBF_ofBits, K.toBF_ofBits, K.toBF_ofBits]
  show BF64.ofBitVec (BitVec.ofNat 64 (reduceN (clmulN a b >>> 64) (clmulN a b % w64))) =
    BF64.mul (BF64.ofBitVec (BitVec.ofNat 64 a)) (BF64.ofBitVec (BitVec.ofNat 64 b))
  rw [hr', BF64.mul]
  congr 1
  show _ = BF64.reduce (BinaryField.carryLessMul (w := 128) (BitVec.ofNat 64 a) (BitVec.ofNat 64 b))
  rw [hcl, ← hw, ← BF64.reduce_wide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, UInt64.toNat_toBitVec, reduce_toNat, hhi, hlo]
  exact Nat.mod_eq_of_lt (by rw [← hhi, ← hlo, ← reduce_toNat]; exact UInt64.toNat_lt _)

/-- **A product of `K` on its words**: the form a kernel decision multiplies by native operations on
`ℕ`, rather than bit by bit through `BitVec`. -/
theorem K.mul_eq_ofBits_mulN (a b : K) :
    a * b = K.ofBits (mulN a.toBitVec.toNat b.toBitVec.toNat) := by
  rw [ofBits_mulN, K.ofBits_toNat, K.ofBits_toNat]

end

end LeanVM.Parameters
