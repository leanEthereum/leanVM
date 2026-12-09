/-
  LeanVM.Guest.B1.Sig.SpEncDigits

  The encoding's two cells, as `sp_wots` checks them, are the target-sum code's digits of the
  encoding hash.
-/

module

public import LeanVM.Guest.B1.Sig.SpDigits
public import LeanVM.Guest.B1.Sig.SpWotsSound
public import LeanVM.Guest.B1.Sig.SpWotsBridge
import LeanVM.Guest.B1.Sig.Bytes

/-!
# The encoding's digits

`sp_wots` checks its encoding's two cells against its groups' digits: the first cell the sum of
the first `16` groups' constants `spDigitsC p (a p)`, the second the last `8` groups'
(`SpWotsOk`). Each constant lays its group's three digits as two-bit fields at the bytes and bits
`base_2b` reads them from (`encPlace`), so the sum is their `xor` (`spDigitsC_xor`,
`eOfNat128_xor`). When the cells are the window at byte `4` of the 18-byte encoding hash `D`
(`wcell 2 D`), the field of digit `i` is `D`'s two bits `base_2b` reads (`xorFold_field`):
**`enc_digits`**, and so **`base2bDigits_eq`**.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Value

@[expose] public section

/-- Digit `i`'s place in the encoding's cells: bit `6 - 2 (i mod 4)` of byte `i / 4` of the hash,
the hash at byte `4` of the first cell (`i < 48`), its bytes `12` on at byte `0` of the second. -/
def encPlace (i : ℕ) : ℕ := 8 * (if i < 48 then 4 + i / 4 else (i - 48) / 4) + 2 * (3 - i % 4)

/-- A group's constant is the `xor` of its three digits' fields. -/
theorem spDigitsC_xor : ∀ p < 24, ∀ k < 64,
    spDigitsC p k = xorFields (fun r => k / 4 ^ r % 4) (fun r => encPlace (3 * p + r)) 3 := by
  decide +kernel

/-- The `xor` of `n` numbers. -/
def xorUpTo (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => xorUpTo g n ^^^ g n

theorem xorUpTo_lt {g : ℕ → ℕ} : ∀ {n : ℕ}, (∀ p < n, g p < 2 ^ 128) → xorUpTo g n < 2 ^ 128
  | 0, _ => by simp [xorUpTo]
  | n + 1, hg => Nat.xor_lt_two_pow (xorUpTo_lt fun p hp => hg p (by omega)) (hg n (by omega))

/-- A group's constant fits a cell. -/
theorem spDigitsC_lt : ∀ p < 24, ∀ k < 64, spDigitsC p k < 2 ^ 128 := by
  decide +kernel

private theorem eOfNat128_zero : eOfNat128 0 = 0 := by
  have h := eOfNat128_xor 0 0
  rw [Nat.xor_self] at h
  exact (add_left_cancel (a := eOfNat128 0) (by rw [add_zero]; exact h)).symm

/-- A sum of constants is the constant of their `xor`. -/
theorem sum_lit_xor (g : ℕ → ℕ) : ∀ n, ∑ p ∈ Finset.range n, lit (g p) = eOfNat128 (xorUpTo g n)
  | 0 => by simp [xorUpTo, eOfNat128_zero]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_lit_xor g n, xorUpTo, eOfNat128_xor, lit_eq_eOfNat128]

private theorem xorFields_succ (f q : ℕ → ℕ) (n : ℕ) :
    xorFields f q (n + 1) = xorFields f q n ^^^ f n * 2 ^ q n := by
  have gen : ∀ (L : List ℕ) (a : ℕ), (L ++ [a]).foldr (· ^^^ ·) 0 = L.foldr (· ^^^ ·) 0 ^^^ a := by
    intro L a
    induction L with
    | nil => simp
    | cons x L ih => simp only [List.cons_append, List.foldr_cons, ih, Nat.xor_assoc]
  simp only [xorFields, List.range_succ, List.map_append, List.map_singleton, gen]

/-- Groups of three fields: the `xor` of the groups' `xor`s is the `xor` of all. -/
theorem xorUpTo_groups (f q : ℕ → ℕ) : ∀ n,
    xorUpTo (fun p => xorFields (fun r => f (3 * p + r)) (fun r => q (3 * p + r)) 3) n =
      xorFields f q (3 * n)
  | 0 => by simp [xorUpTo, xorFields]
  | n + 1 => by
    rw [xorUpTo, xorUpTo_groups f q n, show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by omega,
      xorFields_succ f q (3 * n + 1 + 1), xorFields_succ f q (3 * n + 1), xorFields_succ f q (3 * n),
      show (3 : ℕ) = 0 + 1 + 1 + 1 from rfl, xorFields_succ _ _ (0 + 1 + 1),
      xorFields_succ _ _ (0 + 1), xorFields_succ _ _ 0]
    simp only [xorFields, List.range_zero, List.map_nil, List.foldr_nil, Nat.zero_xor,
      Nat.add_zero, Nat.zero_add, Nat.xor_assoc, show 3 * n + 1 + 1 = 3 * n + 2 by omega]

/-- The fields' places in the first cell are distinct and do not straddle. -/
theorem encPlace_apart0 : ∀ j < 48, ∀ i < 48, i ≠ j →
    encPlace i ≠ encPlace j ∧ encPlace i ≠ encPlace j + 1 ∧ encPlace i + 1 ≠ encPlace j := by
  decide

theorem encPlace_apart1 : ∀ j < 24, ∀ i < 24, i ≠ j →
    encPlace (48 + i) ≠ encPlace (48 + j) ∧ encPlace (48 + i) ≠ encPlace (48 + j) + 1 ∧
      encPlace (48 + i) + 1 ≠ encPlace (48 + j) := by
  decide

/-- The two bits at `s + e` of `x · 2^s`, `e + 2 ≤ 128 - s`, modulo `2^128`, are `x`'s at `e`. -/
private theorem field_shift {x s e : ℕ} (h : s + e + 2 ≤ 128) :
    x * 2 ^ s % 2 ^ 128 / 2 ^ (s + e) % 4 = x / 2 ^ e % 4 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, mul_comm,
    Nat.testBit_two_pow_mul]
  by_cases ht : t < 2
  · simp [ht, show t + (s + e) < 128 by omega, show s ≤ t + (s + e) by omega,
      show t + (s + e) - s = t + e by omega]
  · simp [ht]

theorem xorFields_congr {f f' q q' : ℕ → ℕ} {n : ℕ} (hf : ∀ r < n, f r = f' r)
    (hq : ∀ r < n, q r = q' r) : xorFields f q n = xorFields f' q' n := by
  unfold xorFields
  congr 1
  exact List.map_congr_left fun r hr => by
    rw [hf r (List.mem_range.mp hr), hq r (List.mem_range.mp hr)]

theorem xorUpTo_congr {g g' : ℕ → ℕ} : ∀ {n : ℕ}, (∀ p < n, g p = g' p) → xorUpTo g n = xorUpTo g' n
  | 0, _ => rfl
  | n + 1, h => by
    rw [xorUpTo, xorUpTo, xorUpTo_congr fun p hp => h p (by omega), h n (by omega)]

/-- Group `p`'s constant, at its arm `a p`, is the `xor` of its digits' fields, numbered from
digit `3 p`. -/
private theorem group_xor {a : ℕ → ℕ} (ha : ∀ p < 24, a p < 64) {p : ℕ} (hp : p < 24) :
    spDigitsC p (a p) =
      xorFields (fun r => spDigitOf a (3 * p + r)) (fun r => encPlace (3 * p + r)) 3 := by
  rw [spDigitsC_xor p hp (a p) (ha p hp)]
  refine xorFields_congr (fun r hr => ?_) fun _ _ => rfl
  simp only [spDigitOf, spDigit, show (3 * p + r) / 3 = p by omega, show (3 * p + r) % 3 = r by omega]

/-- Two numbers below `2^128` of one cell are equal. -/
private theorem eq_of_eOfNat128 {x y : ℕ} (hx : x < 2 ^ 128) (hy : y < 2 ^ 128)
    (h : eOfNat128 x = eOfNat128 y) : x = y := by
  rw [← cellNat_eOfNat128 hx, ← cellNat_eOfNat128 hy, h]

/-- **The encoding's digits**: when `sp_wots`' encoding cells, its groups' constants' sums, are
the window at byte `4` of `D`, digit `i` of the arms `a` is `D`'s two bits `base_2b` reads. -/
theorem enc_digits {D : ℕ} (hD : D < 2 ^ 144) {a : ℕ → ℕ} (ha : ∀ p < 24, a p < 64)
    (h0 : wcell 2 D 0 = ∑ p ∈ Finset.range 16, lit (spDigitsC p (a p)))
    (h1 : wcell 2 D 1 = ∑ q ∈ Finset.range 8, lit (spDigitsC (16 + q) (a (16 + q))))
    {i : ℕ} (hi : i < 72) : D / 2 ^ (8 * (i / 4) + 6 - 2 * (i % 4)) % 4 = spDigitOf a i := by
  have hf : ∀ j, spDigitOf a j < 4 := fun j => Nat.mod_lt _ (by norm_num)
  have hC : ∀ p < 24, spDigitsC p (a p) < 2 ^ 128 := fun p hp => spDigitsC_lt p hp _ (ha p hp)
  by_cases hi48 : i < 48
  · -- the first cell
    have hX : D * 2 ^ 32 % 2 ^ 128 = xorFields (spDigitOf a) encPlace 48 := by
      rw [sum_lit_xor, wcell, show 16 * 2 = 32 from rfl, show 128 * 0 = 0 from rfl, pow_zero,
        Nat.div_one, ← eOfNat128_mod] at h0
      rw [eq_of_eOfNat128 (Nat.mod_lt _ (by positivity))
        (xorUpTo_lt fun p hp => hC p (by omega)) h0,
        xorUpTo_congr fun p hp => group_xor ha (show p < 24 by omega)]
      exact xorUpTo_groups (spDigitOf a) encPlace 16
    have e : encPlace i = 32 + (8 * (i / 4) + 6 - 2 * (i % 4)) := by
      unfold encPlace; simp only [hi48, ↓reduceIte]; omega
    rw [← field_shift (x := D) (s := 32) (by omega), ← e, hX]
    exact xorFold_field _ _ hi48 hf fun j hj hne => encPlace_apart0 i hi48 j hj hne
  · -- the second cell
    have hX : D / 2 ^ 96 = xorFields (fun j => spDigitOf a (48 + j)) (fun j => encPlace (48 + j)) 24 := by
      have hw : D * 2 ^ (16 * 2) / 2 ^ (128 * 1) = D / 2 ^ 96 := by
        rw [show (2 : ℕ) ^ (128 * 1) = 2 ^ 32 * 2 ^ 96 by norm_num, ← Nat.div_div_eq_div_mul,
          show 16 * 2 = 32 from rfl, Nat.mul_div_cancel _ (by positivity)]
      rw [sum_lit_xor, wcell, hw] at h1
      rw [eq_of_eOfNat128 (by omega)
        (xorUpTo_lt (n := 8) fun q hq => hC (16 + q) (by omega)) h1,
        xorUpTo_congr fun q hq => group_xor ha (show 16 + q < 24 by omega)]
      rw [show (24 : ℕ) = 3 * 8 from rfl, ← xorUpTo_groups]
      refine xorUpTo_congr fun q hq => xorFields_congr (fun r hr => ?_) fun r hr => ?_
      · rw [show 3 * (16 + q) + r = 48 + (3 * q + r) by omega]
      · rw [show 3 * (16 + q) + r = 48 + (3 * q + r) by omega]
    have e : 8 * (i / 4) + 6 - 2 * (i % 4) = 96 + encPlace (48 + (i - 48)) := by
      unfold encPlace; simp only [show ¬ 48 + (i - 48) < 48 by omega, ↓reduceIte]; omega
    rw [e, pow_add, ← Nat.div_div_eq_div_mul, hX,
      xorFold_field _ _ (j := i - 48) (by omega) (fun j => hf _)
        fun j hj hne => encPlace_apart1 (i - 48) (by omega) j hj hne,
      show 48 + (i - 48) = i by omega]

/-- **`base_2b` of the encoding hash is `sp_wots`' digits**, under `enc_digits`' hypotheses. -/
theorem base2bDigits_eq {d : Sphincs.Digest} {a : ℕ → ℕ} (ha : ∀ p < 24, a p < 64)
    (h0 : wcell 2 d.toNat 0 = ∑ p ∈ Finset.range 16, lit (spDigitsC p (a p)))
    (h1 : wcell 2 d.toNat 1 = ∑ q ∈ Finset.range 8, lit (spDigitsC (16 + q) (a (16 + q))))
    (i : Sphincs.ChainIndex) :
    (Sphincs.TargetSum.base2bDigits d i).val = spDigitOf a i.val := by
  rw [← enc_digits (by exact d.isLt) ha h0 h1 i.isLt]
  show (d.extractLsb' (8 * (i.val / 4) + 6 - 2 * (i.val % 4)) 2).toNat = _
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

end
end LeanVM.Guest.B1.Sig
