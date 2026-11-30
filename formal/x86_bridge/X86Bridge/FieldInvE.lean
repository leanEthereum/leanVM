module

public import X86Bridge.FieldInv
public import X86.Pilot.F128Inv

/-!
# The inverse in `E`: the x86 model is `formal/`'s

`F128Inv.invF128` is `F128::inv` (`crates/stable_prover/primitives/src/field/lanes.rs`): the conjugate
`(c0 + x c1) + c1 y` times the inverse of the norm `c0 (c0 + x c1) + c1^2`. In `E = K[y]/(y^2 + x y + 1)` that is the
inverse, `0` at `0` (`invF128_eq`). `mulByG` is the product by `x` (`kOf_mulByG`), the norm the norm (`kOf_normOf`),
and an element times its conjugate is its norm (`mul_conj`), nonzero for a nonzero element.
-/

@[expose] public section

namespace X86Bridge.Field

open Polynomial BinaryField
open LeanVM.Parameters LeanVM.Prover.Fast
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.F128Inv

/-! ## `mulByG`, the conjugate and the norm -/

theorem red64_split (lo hi : BitVec 64) : red64 lo hi = lo ^^^
    (let v := hi ^^^ ((hi >>> 63) ^^^ (hi >>> 61) ^^^ (hi >>> 60)); v ^^^ (v <<< 1) ^^^ (v <<< 3) ^^^ (v <<< 4)) := by
  simp only [red64, BitVec.xor_assoc]

theorem mulByG_red (c : BitVec 64) : mulByG c = red64 (c <<< 1) (c >>> 63) := by
  have h : c >>> 63 = 0 ∨ c >>> 63 = 1 := by
    have : (c >>> 63).toNat < 2 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have := c.isLt
      omega
    rcases (show (c >>> 63).toNat = 0 ∨ (c >>> 63).toNat = 1 by omega) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rw [mulByG, red64_split]
  rcases h with h | h <;> rw [h] <;> congr 1

theorem shl_halves (c : BitVec 64) : (c >>> 63) ++ (c <<< 1) = BitVec.setWidth 128 c <<< 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_append]
  by_cases h1 : k < 64
  · simp [h1, show k < 128 by omega, show k - 1 < 64 by omega]
  · by_cases h2 : k = 64
    · subst h2
      simp
    · simp [h1, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_of_ge c (63 + (k - 64)) (by omega),
        BitVec.getLsbD_of_ge c (k - 1) (by omega)]

/-- **`mul_by_g` is the product by `x`.** -/
theorem kOf_mulByG (c : BitVec 64) : BF64.ofBitVec (mulByG c) = kOf gW * BF64.ofBitVec c := by
  apply BF64.toQuot_injective
  rw [mulByG_red, red64_eq_reduce, shl_halves, toQuot_reduce, BF64.toQuot_mul, toQuot_gW, toQuot_ofBitVec,
    toPoly_shiftLeft_no_overflow (d := 64) _ (by rw [BitVec.toNat_setWidth]; have := c.isLt; omega) (by omega),
    pow_one, show BitVec.setWidth 128 c = zeroExtendTo (w := 128) c from rfl, toPoly_zeroExtendTo _ (by omega), map_mul,
    mul_comm]

theorem kOf_conj0 (c0 c1 : BitVec 64) :
    BF64.ofBitVec (conj0 c0 c1) = BF64.ofBitVec c0 + kOf gW * BF64.ofBitVec c1 := by
  rw [conj0, ← kOf_mulByG]
  rfl

/-- **The norm.** -/
theorem kOf_normOf (c0 c1 : BitVec 64) :
    BF64.ofBitVec (normOf c0 c1) =
      BF64.ofBitVec c0 * BF64.ofBitVec (conj0 c0 c1) + BF64.ofBitVec c1 * BF64.ofBitVec c1 := by
  apply BF64.toQuot_injective
  rw [normOf, red128, red64_halves, toQuot_reduce, toPoly_xor, toPoly_clmul, toPoly_clmul, BF64.toQuot_add,
    BF64.toQuot_mul, BF64.toQuot_mul, toQuot_ofBitVec, toQuot_ofBitVec, toQuot_ofBitVec, map_add, map_mul, map_mul]

/-! ## Products in `E` of limbs -/

/-- The product of two elements of `E` by their limbs: `y^2 = x y + 1`. -/
theorem ofLimbs_mul (x0 x1 y0 y1 : K) :
    E.ofLimbs x0 x1 * E.ofLimbs y0 y1 = E.ofLimbs (x0 * y0 + x1 * y1) (x0 * y1 + x1 * y0 + kOf gW * (x1 * y1)) := by
  have h := W2.toE_mul4 ⟨wOf x0, wOf x1⟩ ⟨wOf y0, wOf y1⟩
  simp only [W2.mul4, W2.toE, kOf_xor, kOf_mulW] at h
  exact h.symm

theorem ofLimbs_eq_zero {u v : K} (h : E.ofLimbs u v = 0) : u = 0 ∧ v = 0 :=
  ⟨congrArg (fun z : E => z.limb 0) h, congrArg (fun z : E => z.limb 1) h⟩

theorem ofLimbs_zero : E.ofLimbs 0 0 = 0 := by
  apply CompPoly.Extension.Ext.ext
  intro i
  fin_cases i <;> rfl

theorem ofLimbs_one : E.ofLimbs 1 0 = 1 := W2.toE_one

/-- **An element times its conjugate is its norm.** -/
theorem mul_conj (a b : K) :
    E.ofLimbs a b * E.ofLimbs (a + kOf gW * b) b = E.ofLimbs (a * (a + kOf gW * b) + b * b) 0 := by
  rw [ofLimbs_mul]
  congr 1
  linear_combination K.add_self (a * b) + K.add_self (kOf gW * (b * b))

/-- **The inverse model is `E`'s inverse**, `0` at `0`. -/
theorem invF128_eq (c0 c1 : BitVec 64) :
    E.ofLimbs (BF64.ofBitVec (invF128 c0 c1).1) (BF64.ofBitVec (invF128 c0 c1).2) =
      (E.ofLimbs (BF64.ofBitVec c0) (BF64.ofBitVec c1))⁻¹ := by
  simp only [invF128, kOf_mulF64, invM_eq, kOf_normOf, kOf_conj0]
  generalize BF64.ofBitVec c0 = a
  generalize BF64.ofBitVec c1 = b
  by_cases hx : E.ofLimbs a b = 0
  · obtain ⟨rfl, rfl⟩ := ofLimbs_eq_zero hx
    rw [hx, inv_zero]
    simp only [mul_zero, add_zero, inv_zero]
    exact ofLimbs_zero
  · have hN : a * (a + kOf gW * b) + b * b ≠ 0 := by
      intro h0
      have hm := mul_conj a b
      rw [h0, ofLimbs_zero] at hm
      obtain ⟨h1, h2⟩ := ofLimbs_eq_zero ((mul_eq_zero.mp hm).resolve_left hx)
      apply hx
      rw [h2, mul_zero, add_zero] at h1
      rw [h1, h2, ofLimbs_zero]
    refine eq_inv_of_mul_eq_one_right ?_
    rw [show E.ofLimbs ((a + kOf gW * b) * (a * (a + kOf gW * b) + b * b)⁻¹) (b * (a * (a + kOf gW * b) + b * b)⁻¹) =
        E.ofLimbs (a + kOf gW * b) b * E.ofLimbs (a * (a + kOf gW * b) + b * b)⁻¹ 0 by
      rw [ofLimbs_mul]; congr 1 <;> ring,
      ← mul_assoc, mul_conj, ofLimbs_mul, ← ofLimbs_one]
    congr 1
    · rw [mul_zero, add_zero, mul_inv_cancel₀ hN]
    · ring

end X86Bridge.Field

end
