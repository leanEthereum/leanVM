module

public import NativeRustcVm.Field.Clmul
import Mathlib.FieldTheory.Finite.Basic

/-!
# The square in `K` and in `E`

`spread a` puts the low 32 bits of `a` at the even positions of a word: each step
`(x | x << s) & m` halves the blocks of bits, so that after the step at `s` the bits of `a` sit in
blocks of `s` at stride `2s` (`Spread`, `Spread.step`, `spread_spread`, `getLsbD_spread`). Over
`GF(2)` a square's coefficients are the root's at the even positions (`coeff_mul_self`, Frobenius),
so `spread a` and `spread (a >> 32)` are the carry-less square's two words
(`spread_eq_clmul_fst`, `spread_shr_eq_clmul_snd`) and `ksquare a` is `kmul a a`
(`ksquare_eq_kmul`), the model's `ksquare` (`ksquare_eq`). `timesX` is the model's `mulX`
(`timesX_eq`), so `EW::square` is the model's `EW.square` (`ewSquare_eq`).
-/

namespace NativeRustcVm.Field

open Polynomial BinaryField

@[expose] public section

/-- Where bit `k` of a word whose bits sit in blocks of `t` at stride `2t` comes from. -/
def spreadIdx (t k : Nat) : Nat := k / (2 * t) * t + k % (2 * t)

/-- `x` holds the bits of `a` in blocks of `t` at stride `2t`, zeros between. -/
def Spread (t : Nat) (a x : BitVec 64) : Prop :=
  ∀ k < 64, x.getLsbD k = (decide (k % (2 * t) < t) && a.getLsbD (spreadIdx t k))

end

public section

/-! ## `spread` -/

theorem getLsbD_spreadStep (s : Nat) (m x : BitVec 64) {k : Nat} (hk : k < 64) :
    (spreadStep s m x).getLsbD k =
      (m.getLsbD k && (x.getLsbD k || (decide (s ≤ k) && x.getLsbD (k - s)))) := by
  simp only [spreadStep, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hk,
    decide_true, Bool.true_and]
  by_cases hs : s ≤ k
  · simp [hs, Nat.not_lt.mpr hs, Bool.and_comm]
  · simp [hs, Nat.lt_of_not_le hs, Bool.and_comm]

/-- **A step of `spread`** halves the blocks, given where each bit then comes from. -/
theorem Spread.step {s : Nat} {a x m : BitVec 64} (hx : Spread (2 * s) a x)
    (hm : ∀ k < 64, m.getLsbD k = decide (k % (2 * s) < s))
    (hidx : ∀ k < 64, k % (2 * s) < s →
      (k % (2 * (2 * s)) < 2 * s ∧ ¬ (s ≤ k ∧ (k - s) % (2 * (2 * s)) < 2 * s) ∧
        spreadIdx (2 * s) k = spreadIdx s k) ∨
      (¬ k % (2 * (2 * s)) < 2 * s ∧ s ≤ k ∧ (k - s) % (2 * (2 * s)) < 2 * s ∧
        spreadIdx (2 * s) (k - s) = spreadIdx s k)) :
    Spread s a (spreadStep s m x) := by
  intro k hk
  rw [getLsbD_spreadStep s m x hk, hm k hk, hx k hk]
  by_cases h1 : k % (2 * s) < s
  · have hks : k - s < 64 := by omega
    rcases hidx k hk h1 with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4, h5⟩
    · by_cases h5 : s ≤ k
      · rw [hx (k - s) hks]
        have h6 : ¬ (k - s) % (2 * (2 * s)) < 2 * s := fun h ↦ h3 ⟨h5, h⟩
        simp [h1, h2, h4, h5, h6]
      · simp [h1, h2, h4, h5]
    · rw [hx (k - s) hks]
      simp [h1, h2, h3, h4, h5]
  · simp [h1]

/-- The low 32 bits: blocks of `32` at stride `64`. -/
theorem spread_init (a : BitVec 64) : Spread 32 a (a &&& 0x00000000FFFFFFFF#64) := by
  intro k hk
  have hm : ∀ k < 64, (0x00000000FFFFFFFF#64).getLsbD k = decide (k % (2 * 32) < 32) := by
    decide +kernel
  have hi : spreadIdx 32 k = k := by unfold spreadIdx; omega
  rw [BitVec.getLsbD_and, hm k hk, hi, Bool.and_comm]

/-- **`spread`**: the bits of `a` one at every other position. -/
theorem spread_spread (a : BitVec 64) : Spread 1 a (spread a) :=
  ((((((spread_init a).step (s := 16) (by decide +kernel) (by decide +kernel)).step (s := 8)
    (by decide +kernel) (by decide +kernel)).step (s := 4) (by decide +kernel)
    (by decide +kernel)).step (s := 2) (by decide +kernel) (by decide +kernel)).step (s := 1)
    (by decide +kernel) (by decide +kernel))

theorem getLsbD_spread (a : BitVec 64) {k : Nat} (hk : k < 64) :
    (spread a).getLsbD k = (decide (k % 2 = 0) && a.getLsbD (k / 2)) := by
  rw [spread_spread a k hk]
  by_cases h : k % 2 = 0
  · have hi : spreadIdx 1 k = k / 2 := by unfold spreadIdx; omega
    simp [h, hi]
  · simp [h, show ¬ k % 2 < 1 by omega]

/-! ## The carry-less square -/

/-- **In characteristic two a square's coefficients** are the root's at the even positions. -/
theorem coeff_mul_self (p : (ZMod 2)[X]) (k : ℕ) :
    (p * p).coeff k = if k % 2 = 0 then p.coeff (k / 2) else 0 := by
  rw [← pow_two, ← ZMod.expand_card (p := 2) p, coeff_expand (by norm_num)]
  simp [Nat.dvd_iff_mod_eq_zero]

theorem zb_inj {x y : Bool} (h : zb x = zb y) : x = y := by
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

/-- The low word of the carry-less square is `spread a`. -/
theorem spread_eq_clmul_fst (a : BitVec 64) : spread a = (clmul a a).1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  apply zb_inj
  rw [show (clmul a a).1 = clmulLow a a from rfl, coeff_clmulLow a a hk, coeff_mul_self,
    getLsbD_spread a hk]
  by_cases h : k % 2 = 0
  · simp [h, coeff_toPoly]
  · simp [h, zb]

/-- The high word of the carry-less square is `spread (a >> 32)`. -/
theorem spread_shr_eq_clmul_snd (a : BitVec 64) : spread (a >>> 32) = (clmul a a).2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  apply zb_inj
  rw [← coeff_toPoly (clmul a a).2 k, coeff_clmul_snd, coeff_mul_self, getLsbD_spread _ hk,
    BitVec.getLsbD_ushiftRight]
  by_cases h : k % 2 = 0
  · simp only [show (64 + k) % 2 = 0 by omega, ↓reduceIte]
    rw [coeff_toPoly, show (64 + k) / 2 = 32 + k / 2 by omega]
    simp [h]
  · simp only [show ¬ (64 + k) % 2 = 0 by omega, ↓reduceIte]
    simp [h, zb]

/-- **`ksquare` is the product by itself.** -/
theorem ksquare_eq_kmul (a : BitVec 64) : ksquare a = kmul a a := by
  rw [ksquare, spread_eq_clmul_fst, spread_shr_eq_clmul_snd]
  rfl

/-- **`ksquare` is the model's.** -/
theorem ksquare_eq (a : BitVec 64) :
    ksquare a = (NativeVm.Model.ksquare (UInt64.ofBitVec a)).toBitVec := by
  rw [ksquare_eq_kmul, kmul_eq]
  rfl

/-! ## The square in `E` -/

/-- **`times_x` is the model's `mulX`.** -/
theorem timesX_eq (a : BitVec 64) :
    timesX a = (NativeVm.Model.mulX (UInt64.ofBitVec a)).toBitVec := by
  simp only [timesX, NativeVm.Model.mulX, UInt64.toBitVec_xor, UInt64.toBitVec_and,
    UInt64.toBitVec_sub, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight]
  rfl

/-- **`EW::square` is the model's `EW.square`.** -/
theorem ewSquare_eq (a0 a1 : BitVec 64) :
    ewSquare a0 a1 =
      ((NativeVm.Model.EW.square ⟨.ofBitVec a0, .ofBitVec a1⟩).c0.toBitVec,
        (NativeVm.Model.EW.square ⟨.ofBitVec a0, .ofBitVec a1⟩).c1.toBitVec) := by
  simp only [ewSquare, ksquare_eq a0, ksquare_eq a1, timesX_eq, NativeVm.Model.EW.square,
    UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec]

end

end NativeRustcVm.Field
