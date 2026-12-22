module

public import ProverAsm.Model.KeccakGkr.Power.Value
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# `PowerField::new` and Barrett's reduction

`PowerField::new` divides `x^384` by `M = x^192 + modulus`, one bit at a time from bit `384` down
to `192`, and keeps the quotient's bits below `192` as Barrett's constant. This module models that
loop and proves that `reduce4`'s quotient of a word `h` at `x^192` is then exact: `h·x^192 + q·M`
has no bit at or above `192` (`PowerField.Valid.exact`), so `new` gives a valid field once the
modulus is `s^192`.

The argument is in `GF(2)[X]`, where `wordsAt` at `X` is the polynomial of the words: with
`x^384 = (x^192 + B)·M + R`, `deg R < 192`, and `h·(x^192 + B) = x^192·q + L`, `deg L < 192`,
`x^384·(h + q + top(q·modulus)) = x^192·low(q·modulus) + L·M + h·R` has degree below `384`, so
the sum on the left is zero.
-/

namespace ProverAsm.Model.KeccakGkr.Power

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr.Layer (mulWide)
open Polynomial

@[expose] public section

/-! ## The model -/

/-- The modulus's three words side by side. -/
def modulusNat (m : Nat → Nat) : Nat := m 0 ||| m 1 <<< 64 ||| m 2 <<< 128

/-- One step of `PowerField::new`'s long division at `bit`, on the dividend and Barrett's
constant as numbers (their words side by side): if the dividend has `bit`, subtract
`(x^192 + modulus)·x^(bit - 192)` and record the quotient bit below `192`. -/
def divStep (m : Nat) (st : Nat × Nat) (bit : Nat) : Nat × Nat :=
  if st.1.testBit bit then
    let shift := bit - 192
    (st.1 ^^^ 1 <<< bit ^^^ m <<< shift, if shift < 192 then st.2 ||| 1 <<< shift else st.2)
  else st

/-- The loop `for bit in (192..192 + n).rev()`. -/
def divLoop (m : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, st => st
  | n + 1, st => divLoop m n (divStep m st (192 + n))

/-- `PowerField::new`'s constants from the modulus (`to_poly(s^192)`): Barrett's constant is the
quotient of `x^384` by `x^192 + modulus` without its leading term, word `k` its bits
`64k, …, 64k + 63`. -/
def PowerField.ofModulus (m : Nat → Nat) : PowerField where
  modulus := m
  barrett := fun k ↦ (divLoop (modulusNat m) 193 (2 ^ 384, 0)).2 >>> (64 * k) % 2 ^ 64

/-! ## Binary polynomials in `GF(2)[X]` -/

/-- No coefficient at or above `n`: degree below `n`. -/
private def Low (n : Nat) (p : (ZMod 2)[X]) : Prop := ∀ t, n ≤ t → p.coeff t = 0

/-- The coefficients of a binary polynomial are its bits. -/
private theorem coeff_bitsAt (n p t : Nat) :
    (bitsAt n p (X : (ZMod 2)[X])).coeff t = if t < n ∧ p.testBit t then 1 else 0 := by
  rw [bitsAt_eq_sum, finsetSum_coeff]
  simp only [apply_ite (fun q : (ZMod 2)[X] ↦ q.coeff t), coeff_X_pow, coeff_zero]
  by_cases ht : t < n
  · rw [Finset.sum_eq_single t (fun u _ hu ↦ by simp [Ne.symm hu]) (fun h ↦ absurd
      (Finset.mem_range.mpr ht) h)]
    simp [ht]
  · rw [Finset.sum_eq_zero fun u hu ↦ by
      have : u ≠ t := fun h ↦ ht (h ▸ Finset.mem_range.mp hu)
      simp [Ne.symm this]]
    simp [ht]

/-- A polynomial of `n` bits has degree below `n`. -/
private theorem low_bitsAt (n p : Nat) : Low n (bitsAt n p (X : (ZMod 2)[X])) := fun t ht ↦ by
  rw [coeff_bitsAt]; simp; omega

/-- Two numbers below `2^n` with the same polynomial are equal. -/
private theorem eq_of_bitsAt_eq {n a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : bitsAt n a (X : (ZMod 2)[X]) = bitsAt n b X) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < n
  · have := congrArg (·.coeff t) h
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    simp only [coeff_bitsAt, ht, true_and] at this
    by_cases h1 : a.testBit t <;> by_cases h2 : b.testBit t <;> simp_all
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- A degree bound holds above it. -/
private theorem low_mono {m n : Nat} (h : m ≤ n) {p : (ZMod 2)[X]} (hp : Low m p) : Low n p :=
  fun t ht ↦ hp t (by omega)

/-- A sum keeps a degree bound. -/
private theorem low_add {n : Nat} {p q : (ZMod 2)[X]} (hp : Low n p) (hq : Low n q) : Low n (p + q) :=
  fun t ht ↦ by rw [coeff_add, hp t ht, hq t ht, add_zero]

/-- `X^k` raises a degree bound by `k`. -/
private theorem low_X_pow_mul (k : Nat) {n : Nat} {p : (ZMod 2)[X]} (hp : Low n p) :
    Low (k + n) (X ^ k * p) := fun t ht ↦ by
  rw [coeff_X_pow_mul']
  split_ifs
  · exact hp _ (by omega)
  · rfl

/-- A product of degrees below `n` and `m` has degree below `n + m - 1`. -/
private theorem low_mul {n m T : Nat} {p q : (ZMod 2)[X]} (hp : Low n p) (hq : Low m q) (hT : n + m ≤ T + 1)
    : (p * q).coeff T = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun ⟨i, j⟩ hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases hi : n ≤ i
  · rw [hp i hi, zero_mul]
  · rw [hq j (by simp only at hij; omega), mul_zero]

/-- Three words have degree below `192`. -/
private theorem low_wordsAt3 (w : Nat → Nat) : Low 192 (wordsAt 3 w (X : (ZMod 2)[X])) := by
  simp only [wordsAt, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  exact low_add (low_add (low_mono (by decide) (low_X_pow_mul _ (low_bitsAt 64 _)))
    (low_mono (by decide) (low_X_pow_mul _ (low_bitsAt 64 _))))
    (low_mono (by decide) (low_X_pow_mul _ (low_bitsAt 64 _)))

private theorem two_eq_zero : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero

/-! ## The long division -/

/-- The modulus's words side by side are its polynomial. -/
private theorem bitsAt_modulusNat {m : Nat → Nat} (hm : Words 3 m) :
    bitsAt 192 (modulusNat m) (X : (ZMod 2)[X]) = wordsAt 3 m X := by
  have h0 := hm 0 (by decide)
  have h1 := hm 1 (by decide)
  have h2 := hm 2 (by decide)
  have hlow : modulusNat m % 2 ^ 64 = m 0 := by
    apply Nat.eq_of_testBit_eq; intro t
    simp only [modulusNat, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases ht : t < 64
    · simp [ht, show ¬ 64 ≤ t by omega, show ¬ 128 ≤ t by omega]
    · simp [ht, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by decide)
        (by omega : 64 ≤ t)))]
  have hmid : modulusNat m >>> 64 % 2 ^ 64 = m 1 := by
    apply Nat.eq_of_testBit_eq; intro t
    simp only [modulusNat, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_or,
      Nat.testBit_shiftLeft]
    by_cases ht : t < 64
    · simp [ht, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by decide)
        (by omega : 64 ≤ 64 + t))), show ¬ 128 ≤ 64 + t by omega]
    · simp [ht, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide)
        (by omega : 64 ≤ t)))]
  have htop : modulusNat m >>> 64 >>> 64 % 2 ^ 64 = m 2 := by
    apply Nat.eq_of_testBit_eq; intro t
    simp only [modulusNat, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_or,
      Nat.testBit_shiftLeft]
    by_cases ht : t < 64
    · simp [ht, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by decide)
        (by omega : 64 ≤ 64 + (64 + t)))), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1
        (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ 64 + t))),
        show 128 ≤ 64 + (64 + t) by omega, show 64 + (64 + t) - 128 = t by omega]
    · simp [ht, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide)
        (by omega : 64 ≤ t)))]
  rw [show 192 = 64 + (64 + 64) from rfl, bitsAt_split, bitsAt_split, hlow, hmid,
    ← bitsAt_mod_two_pow 64 (_ >>> 64 >>> 64), htop]
  simp only [wordsAt, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- The loop's invariant with `n` bits left: the dividend is below `2^(192 + n)`, the recorded
quotient bits are at `n` and above, below `192`, and `x^384 = (x^192 + B)·M + D`. -/
private structure DivInv (m : Nat) (n : Nat) (st : Nat × Nat) : Prop where
  dividend_lt : st.1 < 2 ^ (192 + n)
  low_clear : ∀ i < n, st.2.testBit i = false
  quotient_lt : st.2 < 2 ^ 192
  eq : (X : (ZMod 2)[X]) ^ 384 =
    (X ^ 192 + bitsAt 192 st.2 X) * (X ^ 192 + bitsAt 192 m X) + bitsAt 385 st.1 X

private theorem testBit_false_of_lt {a i k : Nat} (ha : a < 2 ^ k) (hi : k ≤ i) :
    a.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hi))

/-- One step keeps the invariant, with one bit fewer left. -/
private theorem divInv_step {m n : Nat} (hm : m < 2 ^ 192) (hn : n < 192) {st : Nat × Nat}
    (h : DivInv m (n + 1) st) : DivInv m n (divStep m st (192 + n)) := by
  obtain ⟨hD, hlow, hB, heq⟩ := h
  by_cases hbit : st.1.testBit (192 + n)
  · have hshift : 192 + n - 192 = n := by omega
    simp only [divStep, hbit, ite_true, hshift, hn, Nat.one_shiftLeft]
    have hor : st.2 ||| 2 ^ n = st.2 ^^^ 2 ^ n := by
      apply Nat.eq_of_testBit_eq; intro t
      simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases ht : n = t
      · subst ht; simp [hlow n (by omega)]
      · simp [ht]
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Nat.lt_pow_two_of_testBit
      intro i hi
      simp only [Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_shiftLeft]
      by_cases hi' : i = 192 + n
      · subst hi'
        simp [hbit, testBit_false_of_lt hm (le_refl 192)]
      · have h1 := testBit_false_of_lt hD (show 192 + (n + 1) ≤ i by omega)
        have h2 := testBit_false_of_lt hm (show 192 ≤ i - n by omega)
        simp [h1, h2, Ne.symm hi']
    · intro i hi
      simp only [Nat.testBit_or, Nat.testBit_two_pow, hlow i (by omega)]
      simp; omega
    · exact Nat.or_lt_two_pow hB (Nat.pow_lt_pow_right (by decide) hn)
    · have hsh : bitsAt 385 (m <<< n) (X : (ZMod 2)[X]) = X ^ n * bitsAt 192 m X := by
        rw [show 385 = (192 + n) + (193 - n) by omega,
          bitsAt_of_lt (show m <<< n < 2 ^ (192 + n) by
            rw [Nat.shiftLeft_eq, Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos n)),
          bitsAt_shiftLeft]
      rw [hor, bitsAt_xor, bitsAt_xor, bitsAt_xor, hsh, bitsAt_two_pow (by omega),
        bitsAt_two_pow (by omega), heq]
      linear_combination (-(X ^ n * X ^ 192 + X ^ n * bitsAt 192 m X)) * two_eq_zero
  · simp only [divStep, hbit]
    refine ⟨?_, fun i hi ↦ hlow i (by omega), hB, heq⟩
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_cases hi' : i = 192 + n
    · subst hi'; simpa using hbit
    · exact testBit_false_of_lt hD (show 192 + (n + 1) ≤ i by omega)

/-- The loop keeps the invariant. -/
private theorem divInv_loop {m : Nat} (hm : m < 2 ^ 192) :
    ∀ n ≤ 192, ∀ st, DivInv m n st → DivInv m 0 (divLoop m n st) := by
  intro n
  induction n with
  | zero => intro _ st h; exact h
  | succ n ih => intro hn st h; exact ih (by omega) _ (divInv_step hm (by omega) h)

/-- After the loop, `x^384 = (x^192 + B)·M + D` with `D` and `B` below `2^192`. -/
private theorem divLoop_inv {m : Nat} (hm : m < 2 ^ 192) : DivInv m 0 (divLoop m 193 (2 ^ 384, 0)) := by
  have hfirst : divStep m (2 ^ 384, 0) (192 + 192) = (m <<< 192, 0) := by
    show divStep m (2 ^ 384, 0) 384 = _
    simp only [divStep, Nat.testBit_two_pow_self, ite_true, Nat.one_shiftLeft, Nat.xor_self,
      Nat.zero_xor, show 384 - 192 = 192 from rfl, lt_irrefl, ite_false]
  rw [divLoop, hfirst]
  refine divInv_loop hm 192 le_rfl _ ⟨?_, fun _ _ ↦ by simp, Nat.two_pow_pos _, ?_⟩
  · rw [Nat.shiftLeft_eq, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos _)
  · have hsh : bitsAt 385 (m <<< 192) (X : (ZMod 2)[X]) = X ^ 192 * bitsAt 192 m X := by
      rw [show 385 = (192 + 192) + 1 by rfl,
        bitsAt_of_lt (show m <<< 192 < 2 ^ (192 + 192) by
          rw [Nat.shiftLeft_eq, Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos _)),
        bitsAt_shiftLeft]
    rw [hsh, bitsAt_zero_poly]
    linear_combination (-(X : (ZMod 2)[X]) ^ 192 * bitsAt 192 m X) * two_eq_zero

/-! ## Exactness -/

/-- **`PowerField::new` gives a valid field** once its modulus is `s^192`
(`PowerBasis::to_poly`'s contract): Barrett's quotient of a word is exact. -/
theorem PowerField.valid_ofModulus {m : Nat → Nat} (hm : Words 3 m) {s : E}
    (hs : wordsAt 3 m s = s ^ 192) : (PowerField.ofModulus m).Valid s := by
  have hmlt : modulusNat m < 2 ^ 192 := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    simp only [modulusNat, Nat.testBit_or, Nat.testBit_shiftLeft]
    simp [testBit_false_of_lt (hm 0 (by decide)) (show 64 ≤ i by omega),
      testBit_false_of_lt (hm 1 (by decide)) (show 64 ≤ i - 64 by omega),
      testBit_false_of_lt (hm 2 (by decide)) (show 64 ≤ i - 128 by omega)]
  have hbw : Words 3 (PowerField.ofModulus m).barrett := fun _ _ ↦ Nat.mod_lt _ (by decide)
  refine ⟨hm, hbw, hs, fun h hh ↦ ?_⟩
  obtain ⟨hD, -, hB, heq⟩ := divLoop_inv hmlt
  set F := PowerField.ofModulus m
  set B := (divLoop (modulusNat m) 193 (2 ^ 384, 0)).2
  set D := (divLoop (modulusNat m) 193 (2 ^ 384, 0)).1
  have hb2 : F.barrett 2 < 2 ^ 64 := hbw 2 (by decide)
  have hq : F.quot h < 2 ^ 64 := Nat.xor_lt_two_pow hh (mulWide_shiftRight_lt hh hb2)
  have hrem : Words 4 (F.rem h) :=
    words_addMul (fun _ _ ↦ hq) hm (fun _ _ ↦ Nat.two_pow_pos _)
  refine eq_of_bitsAt_eq (n := 64) (hrem 3 (by decide)) (Nat.xor_lt_two_pow hq hh) ?_
  -- Names for the polynomials at `X`.
  set x : (ZMod 2)[X] := X
  set Ph := bitsAt 64 h x
  set Pq := bitsAt 64 (F.quot h) x
  set R3 := bitsAt 64 (F.rem h 3) x
  set W3 := wordsAt 3 (F.rem h) x
  set mp := wordsAt 3 m x
  set lo := bitsAt 64 (mulWide h (F.barrett 2) % 2 ^ 64) x
  set Pt := bitsAt 64 (mulWide h (F.barrett 2) >>> 64) x
  set Blo := bitsAt 128 (B % 2 ^ 128) x
  set L := x ^ 128 * lo + Ph * Blo
  set Rr := bitsAt 192 D x
  -- `x^384 = (x^192 + B)·M + D`.
  have hE1 : x ^ 384 = (x ^ 192 + bitsAt 192 B x) * (x ^ 192 + mp) + Rr := by
    rw [heq, bitsAt_modulusNat hm, show 385 = 192 + 193 from rfl, bitsAt_of_lt hD]
  -- `h·(x^192 + B) = x^192·q + L`.
  have hB2 : bitsAt 64 (F.barrett 2) x = bitsAt 64 (B >>> 128) x := by
    rw [show F.barrett 2 = B >>> (64 * 2) % 2 ^ 64 from rfl, bitsAt_mod_two_pow]
  have hHB : Ph * (x ^ 192 + bitsAt 192 B x) = x ^ 192 * Pq + L := by
    have hsplit := bitsAt_split 128 64 B x
    have hmul := bitsAt_mulWide hh hb2 x
    have hquot : Pq = Ph + Pt := bitsAt_xor 64 h _ x
    rw [show (128 + 64 : Nat) = 192 from rfl, ← hB2] at hsplit
    rw [hsplit, hquot]
    linear_combination x ^ 128 * hmul +
      (Ph * x ^ 128 * bitsAt 64 (F.barrett 2) x - x ^ 128 * lo - x ^ 192 * Pt) * two_eq_zero
  -- `q·modulus = low + x^192·top`.
  have hE5 : W3 + x ^ 192 * R3 = Pq * mp := by
    have := wordsAt_addMul (N := 4) le_rfl (fun _ _ ↦ hq) hm (fun _ ↦ 0) x
    rw [wordsAt_zero_words, zero_add, wordsAt_one, wordsAt_succ] at this
    exact this
  have hS : x ^ 384 * (Ph + Pq + R3) = x ^ 192 * W3 + L * (x ^ 192 + mp) + Ph * Rr := by
    linear_combination Ph * hE1 + (x ^ 192 + mp) * hHB + x ^ 192 * hE5 +
      (x ^ 384 * Pq - x ^ 192 * W3 + x ^ 192 * Pq * mp) * two_eq_zero
  have hL : Low 192 L := low_add (low_X_pow_mul 128 (low_bitsAt 64 _))
    fun T hT ↦ low_mul (low_bitsAt 64 h) (low_bitsAt 128 _) (by omega)
  have hM : Low 193 (x ^ 192 + mp) :=
    low_add (fun T hT ↦ by rw [coeff_X_pow]; split_ifs <;> first | omega | rfl)
      (low_mono (by decide) (low_wordsAt3 m))
  have hzero : Ph + Pq + R3 = 0 := by
    ext t
    rw [coeff_zero, ← coeff_X_pow_mul _ 384 t, hS, coeff_add, coeff_add,
      low_X_pow_mul 192 (low_wordsAt3 _) _ (by omega), low_mul hL hM (by omega),
      low_mul (low_bitsAt 64 h) (low_bitsAt 192 D) (by omega), add_zero, add_zero]
  rw [bitsAt_xor]
  linear_combination hzero - (Pq + Ph) * two_eq_zero

end

end ProverAsm.Model.KeccakGkr.Power
