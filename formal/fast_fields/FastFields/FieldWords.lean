/-
  FastFields.FieldWords

  Multiplication in CompPoly's `GF(2^64)` on machine words: the carry-less product on `UInt64`
  words and the reduction by `x^64 = x^4 + x^3 + x + 1` as shifts, proved equal to `BF64.mul` and
  swapped in for compilation, with CompPoly's instances restated to be compiled with it.
  Candidate for CompPoly.

  Speed only: `@[csimp]` lemmas, each proved, that change how the statement's definitions are
  compiled and nothing they mean. Not part of what a reviewer of `Statement/` reads.
-/

module

public import CompPoly.Fields.Binary.BF64
import Mathlib.Tactic.Ring

/-!
# `GF(2^64)` arithmetic on machine words

`BF64.mul a b` reduces `carryLessMul (w := 128) a b`, a fold over the 64 bits of `a` on
`BitVec 128`; compiled, every step is arbitrary-precision arithmetic on `Nat`. This module
computes the same product on `UInt64` words:

* `tailHigh h`, `tailLow h` are the two words of the carry-less product of `h` by the reduction
  constant `0x1B`, as shifts (`carryLessMul_reductionConstant`), and `reduceWords hi lo` is
  `BF64.reduce` on the words `(hi, lo)` of a 128-bit value (`reduceWords_eq`);
* `mulShift a bhi blo hi lo` is the fold of `carryLessMul`, the remaining bits of the first factor
  in `a`, the shifted second factor in the words `(bhi, blo)` and the 128-bit accumulator in the
  words `(hi, lo)`, then reduced (`mulShift_eq`): the product a bit at a time, which
  `LeanVM.Parameters.MulN` follows in the kernel;
* `clmulFrom x y` is the carry-less product four bits at a time: Horner's rule on the nibbles of
  `x`, the products of `y` by the sixteen nibbles read from a table (`mulTable`), proved on
  polynomials (`toPoly_clmulFrom`);
* `mulWords` is the product: the other factor masked when the smaller is `0` or `1`, `mulShift`
  when it has at most four bits and `clmulFrom` reduced otherwise, and `mul_eq_mulWords` is the `@[csimp]` lemma that compiles `BF64.mul` as
  `mulWords`.

A `@[csimp]` lemma acts on code compiled where it is visible. CompPoly's instances, its inverse,
and the extension field's operations specialised to them were compiled without it, so the
instances are restated here, each by a `@[csimp]` lemma proved by `rfl`.

This is a candidate for CompPoly. `Statement.Field` imports it, so the statement's own definitions
(the verifier, the guest's specification, LeanDA) and every module of the repository compile `K`
and `E` arithmetic on words, including the closed constants of the verifier, which are evaluated
when a program starts. Nothing here transcribes a source.
-/

namespace BF64

open BinaryField Polynomial

@[expose] public section

/-! ## Pairs of words -/

/-- The 128-bit value of a pair of words, high word first. -/
def wordsToBitVec (w : UInt64 × UInt64) : BitVec 128 := w.1.toBitVec ++ w.2.toBitVec

/-- The `xor` of two pairs of words is the `xor` of their values. -/
theorem wordsToBitVec_xor (hi lo hi' lo' : UInt64) :
    wordsToBitVec (hi ^^^ hi', lo ^^^ lo') =
      wordsToBitVec (hi, lo) ^^^ wordsToBitVec (hi', lo') := by
  simp only [wordsToBitVec, UInt64.toBitVec_xor]
  rw [BitVec.xor_append]

/-- A word, widened, is the pair `(0, b)`. -/
theorem wordsToBitVec_zero_left (b : UInt64) :
    wordsToBitVec (0, b) = zeroExtendTo (w := 128) b.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [wordsToBitVec, zeroExtendTo, BitVec.getLsbD_append, BitVec.getLsbD_setWidth]
  split_ifs with h1
  · simp [hk]
  · simp [BitVec.getLsbD_of_ge b.toBitVec k (by omega)]

/-- Shifting a pair of words left by one bit. -/
theorem wordsToBitVec_shiftLeft_one (hi lo : UInt64) :
    wordsToBitVec ((hi <<< 1) ||| (lo >>> 63), lo <<< 1) = wordsToBitVec (hi, lo) <<< 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [wordsToBitVec, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, BitVec.getLsbD_or]
  simp
  rcases (show k < 64 ∨ k = 64 ∨ 64 < k by omega) with h1 | h1 | h1
  · simp [h1, hk, show k - 1 < 64 by omega]
  · subst h1
    simp
  · rw [BitVec.getLsbD_of_ge lo.toBitVec (63 + (k - 64)) (by omega)]
    simp [show ¬ k < 64 by omega, show ¬ k - 1 < 64 by omega, show k - 64 < 64 by omega,
      show k - 64 ≠ 0 by omega, show k ≠ 0 by omega, show k - 64 - 1 = k - 1 - 64 by omega, hk]

/-- The mask of `mulShift`: all ones if the low bit of `a` is set, zero otherwise. -/
theorem and_mask (x a : UInt64) :
    x &&& (0 - (a &&& 1)) = if a.toBitVec.getLsbD 0 then x else 0 := by
  have hbit : a &&& 1 = if a.toBitVec.getLsbD 0 then 1 else 0 := by
    rw [← UInt64.toBitVec_inj]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      cases h : a.toBitVec.getLsbD 0 <;> simpa [BitVec.getLsbD_eq_getElem] using h
    · cases h : a.toBitVec.getLsbD 0 <;> simp [hk0]
  rw [hbit]
  split
  · rw [← UInt64.toBitVec_inj]
    simp only [UInt64.toBitVec_and]
    rw [show (0 - 1 : UInt64).toBitVec = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
  · simp

/-! ## The reduction -/

/-- The low word of `h · (x^4 + x^3 + x + 1)`. -/
@[inline] def tailLow (h : UInt64) : UInt64 := h ^^^ (h <<< 1) ^^^ (h <<< 3) ^^^ (h <<< 4)

/-- The high word of `h · (x^4 + x^3 + x + 1)`. -/
@[inline] def tailHigh (h : UInt64) : UInt64 := (h >>> 63) ^^^ (h >>> 61) ^^^ (h >>> 60)

/-- Polynomials of bit vectors determine them. -/
theorem bitVec_toPoly_injective {w : ℕ} : Function.Injective (toPoly (w := w)) := by
  intro x y hxy
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have := congrArg (fun p ↦ p.coeff k) hxy
  simp only [toPoly_coeff, hk, ↓reduceDIte] at this
  have hx : x.getLsb ⟨k, hk⟩ = x.getLsbD k := rfl
  have hy : y.getLsb ⟨k, hk⟩ = y.getLsbD k := rfl
  rw [hx, hy] at this
  cases hxk : x.getLsbD k <;> cases hyk : y.getLsbD k <;> simp_all

/-- A shifted word, widened, as a pair of words (`0 < j < 64`), the shifts given as words. -/
theorem zeroExtendTo_shiftLeft' (b s t : UInt64) {j : ℕ} (hs : s.toNat = 64 - j)
    (ht : t.toNat = j) (h0 : 0 < j) (h : j < 64) :
    zeroExtendTo (w := 128) b.toBitVec <<< j = wordsToBitVec (b >>> s, b <<< t) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hs' : (s.toBitVec % 64).toNat = 64 - j := by
    rw [BitVec.toNat_umod, UInt64.toNat_toBitVec, hs]; simp; omega
  have ht' : (t.toBitVec % 64).toNat = j := by
    rw [BitVec.toNat_umod, UInt64.toNat_toBitVec, ht]; simp; omega
  simp only [wordsToBitVec, zeroExtendTo, BitVec.getLsbD_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt64.toBitVec_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, hs', ht']
  split_ifs with h1
  · by_cases h2 : k < j
    · simp [h2]
    · simp [h2, hk, show k - j < 128 by omega, h1]
  · by_cases h2 : k - j < 64
    · rw [show 64 - j + (k - 64) = k - j by omega]
      simp [show ¬ k < j by omega, show k - j < 128 by omega, hk]
    · rw [BitVec.getLsbD_of_ge b.toBitVec (64 - j + (k - 64)) (by omega)]
      simp [BitVec.getLsbD_of_ge b.toBitVec (k - j) (by omega)]

/-- **The product by the reduction constant, as shifts.** -/
theorem carryLessMul_reductionConstant (h : UInt64) :
    carryLessMul (w := 128) h.toBitVec reductionConstant =
      wordsToBitVec (tailHigh h, tailLow h) := by
  have hsplit : wordsToBitVec (tailHigh h, tailLow h) =
      wordsToBitVec (0, h) ^^^ wordsToBitVec (h >>> 63, h <<< 1) ^^^
        wordsToBitVec (h >>> 61, h <<< 3) ^^^ wordsToBitVec (h >>> 60, h <<< 4) := by
    simp only [← wordsToBitVec_xor, tailHigh, tailLow, UInt64.zero_xor]
  rw [hsplit, wordsToBitVec_zero_left,
    ← zeroExtendTo_shiftLeft' h 63 1 (j := 1) rfl rfl (by omega) (by omega),
    ← zeroExtendTo_shiftLeft' h 61 3 (j := 3) rfl rfl (by omega) (by omega),
    ← zeroExtendTo_shiftLeft' h 60 4 (j := 4) rfl rfl (by omega) (by omega)]
  apply bitVec_toPoly_injective
  have hlt : (zeroExtendTo (w := 128) h.toBitVec).toNat < 2 ^ 64 := by
    rw [toNat_zeroExtendTo _ (by omega)]; exact h.toBitVec.isLt
  simp only [toPoly_xor, toPoly_carryLessMul _ _ (show 64 + 64 ≤ 128 by omega),
    toPoly_reductionConstant, baseTail_eq,
    toPoly_shiftLeft_no_overflow _ hlt (show 64 + 1 ≤ 128 by omega),
    toPoly_shiftLeft_no_overflow _ hlt (show 64 + 3 ≤ 128 by omega),
    toPoly_shiftLeft_no_overflow _ hlt (show 64 + 4 ≤ 128 by omega),
    toPoly_zeroExtendTo _ (show 64 ≤ 128 by omega)]
  ring

/-- `BF64.reduce` on the words `(hi, lo)` of a 128-bit value: two folds of the high part by
`x^64 = x^4 + x^3 + x + 1`; the first leaves at most four high bits, `tailHigh hi`, and the
second none. -/
@[inline] def reduceWords (hi lo : UInt64) : UInt64 := lo ^^^ tailLow hi ^^^ tailLow (tailHigh hi)

/-- **`reduceWords` is `BF64.reduce`.** -/
theorem reduceWords_eq (hi lo : UInt64) :
    (reduceWords hi lo).toBitVec = reduce (wordsToBitVec (hi, lo)) := by
  have hhigh : ∀ p : UInt64 × UInt64, highHalf (wordsToBitVec p) = p.1.toBitVec := by
    intro p
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [highHalf, wordsToBitVec, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hk,
      decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have hlow : ∀ p : UInt64 × UInt64, lowHalf (wordsToBitVec p) = p.2.toBitVec := by
    intro p
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [lowHalf, wordsToBitVec, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append, ite_eq_left hk]
  have hfold : ∀ p : UInt64 × UInt64,
      foldStep (wordsToBitVec p) = wordsToBitVec (tailHigh p.1, tailLow p.1 ^^^ p.2) := by
    intro p
    rw [foldStep, hhigh, hlow, carryLessMul_reductionConstant, ← wordsToBitVec_zero_left,
      ← wordsToBitVec_xor,
      UInt64.xor_zero]
  rw [reduce, hfold, hfold, hlow]
  simp only [reduceWords, UInt64.toBitVec_xor]
  ac_rfl

/-! ## The product -/

/-- `Fin.foldl n f x` from index `i` on: Lean's loop for `Fin.foldl` before 4.35, whose equations a
module can no longer unfold. -/
def foldlFrom {α : Type} (n : ℕ) (f : α → Fin n → α) (x : α) (i : ℕ) : α :=
  if h : i < n then foldlFrom n f (f x ⟨i, h⟩) (i + 1) else x
termination_by n - i

theorem foldlFrom_lt {α : Type} {n : ℕ} (f : α → Fin n → α) (x : α) {i : ℕ} (h : i < n) :
    foldlFrom n f x i = foldlFrom n f (f x ⟨i, h⟩) (i + 1) := by
  rw [foldlFrom, dite_eq_left h]

theorem foldlFrom_self {α : Type} {n : ℕ} (f : α → Fin n → α) (x : α) : foldlFrom n f x n = x := by
  rw [foldlFrom, dite_eq_right (Nat.lt_irrefl _)]

theorem foldlFrom_succ {α : Type} {n : ℕ} (f : α → Fin (n + 1) → α) (x : α) {i : ℕ}
    (h : i < n + 1) :
    foldlFrom (n + 1) f x i = foldlFrom n (fun x j ↦ f x j.succ) (f x ⟨i, h⟩) i := by
  if h' : i < n then
    rw [foldlFrom_lt _ _ h, foldlFrom_lt _ _ h', foldlFrom_succ _ _ (Nat.succ_lt_succ h')]
    rfl
  else
    cases Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.not_lt.1 h')
    rw [foldlFrom_lt, foldlFrom_self, foldlFrom_self]
termination_by n - i

/-- `Fin.foldl` is the loop from `0`. -/
theorem foldl_eq_foldlFrom {α : Type} (n : ℕ) (f : α → Fin n → α) (x : α) :
    Fin.foldl n f x = foldlFrom n f x 0 := by
  induction n generalizing x with
  | zero => rw [Fin.foldl_zero, foldlFrom_self]
  | succ n ih => rw [Fin.foldl_succ, ih, foldlFrom_succ _ _ (Nat.zero_lt_succ n)]; rfl

/-- Step `j` of the fold `carryLessMul (w := 128) a b`: add `b·x^j` if bit `j` of `a` is set. -/
def clmulStep (a b : BitVec 64) (acc : BitVec 128) (j : Fin 64) : BitVec 128 :=
  if a.getLsbD j then acc ^^^ (zeroExtendTo (w := 128) b <<< (j : ℕ)) else acc

/-- The fold changes nothing from a bit of `a` on which every higher bit is clear. -/
theorem loop_clmulStep_of_clear (a b : BitVec 64) (acc : BitVec 128) (i : ℕ)
    (h : ∀ j, i ≤ j → j < 64 → a.getLsbD j = false) :
    foldlFrom 64 (clmulStep a b) acc i = acc := by
  rw [foldlFrom.eq_def]
  by_cases hi : i < 64
  · rw [dite_eq_left hi, clmulStep, h i le_rfl hi]
    exact loop_clmulStep_of_clear a b acc (i + 1) fun j hj ↦ h j (by omega)
  · rw [dite_eq_right hi]
termination_by 64 - i

/-- If `a >>> i` is zero, the bits of `a` from `i` on are clear. -/
theorem getLsbD_of_ushiftRight_eq_zero (a : BitVec 64) {i : ℕ} (h : a >>> i = 0) :
    ∀ j, i ≤ j → j < 64 → a.getLsbD j = false := by
  intro j hij _
  have := congrArg (fun v : BitVec 64 ↦ v.getLsbD (j - i)) h
  simpa [BitVec.getLsbD_ushiftRight, show i + (j - i) = j by omega] using this

/-- The product from the bits `a` of the first factor not yet added, the second factor shifted
alongside as the words `(bhi, blo)`, into the accumulator `(hi, lo)`, then reduced: the low bit
of `a` adds `(bhi, blo)`, masked rather than branched on, and the loop stops when `a` is
exhausted. -/
def mulShift (a bhi blo hi lo : UInt64) : UInt64 :=
  if a = 0 then reduceWords hi lo
  else
    let mask := 0 - (a &&& 1)
    mulShift (a >>> 1) ((bhi <<< 1) ||| (blo >>> 63)) (blo <<< 1) (hi ^^^ (bhi &&& mask))
      (lo ^^^ (blo &&& mask))
termination_by a.toNat
decreasing_by
  rename_i h
  have : a.toNat ≠ 0 := fun h0 ↦ h (UInt64.toNat_inj.mp (by simpa using h0))
  simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  omega

/-- **`mulShift` is the fold of `carryLessMul` from bit `i`, reduced**, when `a'` holds the bits
of `a` from `i` on and `(bhi, blo)` is `b·x^i`. -/
theorem mulShift_eq (a b a' bhi blo hi lo : UInt64) (i : ℕ)
    (ha : a'.toBitVec = a.toBitVec >>> i)
    (hb : wordsToBitVec (bhi, blo) = zeroExtendTo (w := 128) b.toBitVec <<< i) :
    (mulShift a' bhi blo hi lo).toBitVec =
      reduce (foldlFrom 64 (clmulStep a.toBitVec b.toBitVec) (wordsToBitVec (hi, lo)) i) := by
  rw [mulShift]
  by_cases h0 : a' = 0
  · rw [ite_eq_left h0, reduceWords_eq,
      loop_clmulStep_of_clear _ _ _ _ (getLsbD_of_ushiftRight_eq_zero _ (by rw [← ha, h0]; rfl))]
  · rw [ite_eq_right h0]
    have hlt : i < 64 := by
      by_contra hge
      apply h0
      apply UInt64.toBitVec_inj.mp
      rw [ha]
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge a.toBitVec (i + k) (by omega)]
    have hbit : a'.toBitVec.getLsbD 0 = a.toBitVec.getLsbD i := by
      rw [ha, BitVec.getLsbD_ushiftRight, Nat.add_zero]
    have hacc :
        wordsToBitVec (hi ^^^ (bhi &&& (0 - (a' &&& 1))), lo ^^^ (blo &&& (0 - (a' &&& 1)))) =
          clmulStep a.toBitVec b.toBitVec (wordsToBitVec (hi, lo)) ⟨i, hlt⟩ := by
      rw [and_mask, and_mask, hbit, clmulStep]
      cases a.toBitVec.getLsbD i
      · simp
      · simp [wordsToBitVec_xor, hb]
    have ha' : (a' >>> 1).toBitVec = a.toBitVec >>> (i + 1) := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp [UInt64.toBitVec_shiftRight, ha, BitVec.getLsbD_ushiftRight, Nat.add_assoc,
        Nat.add_comm 1 k]
    have hb' : wordsToBitVec ((bhi <<< 1) ||| (blo >>> 63), blo <<< 1) =
        zeroExtendTo (w := 128) b.toBitVec <<< (i + 1) := by
      rw [wordsToBitVec_shiftLeft_one, hb, BitVec.shiftLeft_add]
    rw [mulShift_eq a b _ _ _ _ _ (i + 1) ha' hb', hacc, foldlFrom.eq_def 64 _ _ i,
      dite_eq_left hlt]
termination_by a'.toNat
decreasing_by
  have : a'.toNat ≠ 0 := fun h ↦ h0 (UInt64.toNat_inj.mp (by simpa using h))
  simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  omega

/-- `BF64.mul` is the reduced loop. -/
theorem mul_eq_mulShift (a b : BF64) :
    mul a b = ofBitVec
      (mulShift (UInt64.ofBitVec a.toBitVec) 0 (UInt64.ofBitVec b.toBitVec) 0 0).toBitVec := by
  have h := mulShift_eq (UInt64.ofBitVec a.toBitVec) (UInt64.ofBitVec b.toBitVec)
    (UInt64.ofBitVec a.toBitVec) 0 (UInt64.ofBitVec b.toBitVec) 0 0 0 (by simp)
    (by rw [wordsToBitVec_zero_left]; simp)
  rw [h, mul, carryLessMul, foldl_eq_foldlFrom]
  rfl

/-! ## The product, four bits at a time

Compiled, the product reads its smaller factor four bits at a time: Horner's rule on its nibbles,
from the top, adding for each the product of the other factor by the nibble, read from a table of
the sixteen. It is proved on polynomials (`toPoly`), where it is the product of the factors
(`toPoly_clmulFrom`). -/

/-- Bounds on the degrees of two polynomials bound their product's by their sum. -/
theorem degree_mul_lt {p q : (ZMod 2)[X]} {a b : ℕ} (hp : p.degree < a) (hq : q.degree < b) :
    (p * q).degree < (a + b : ℕ) := by
  by_cases h0 : p = 0
  · simp [h0]
  by_cases h1 : q = 0
  · simp [h1]
  rw [Polynomial.degree_eq_natDegree h0] at hp
  rw [Polynomial.degree_eq_natDegree h1] at hq
  rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree h1]
  norm_cast at *
  omega

/-- A pair of words shifted left by `j` bits, `0 < j < 64`, the shifts given as words. -/
theorem wordsToBitVec_shiftLeft (hi lo s t : UInt64) {j : ℕ} (hs : s.toNat = 64 - j)
    (ht : t.toNat = j) (h0 : 0 < j) (h : j < 64) :
    wordsToBitVec ((hi <<< t) ^^^ (lo >>> s), lo <<< t) = wordsToBitVec (hi, lo) <<< j := by
  have hs' : (s.toBitVec % 64).toNat = 64 - j := by
    rw [BitVec.toNat_umod, UInt64.toNat_toBitVec, hs]; simp; omega
  have ht' : (t.toBitVec % 64).toNat = j := by
    rw [BitVec.toNat_umod, UInt64.toNat_toBitVec, ht]; simp; omega
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [wordsToBitVec, BitVec.getLsbD_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt64.toBitVec_shiftLeft, UInt64.toBitVec_xor, BitVec.getLsbD_append, BitVec.getLsbD_xor,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, hs', ht']
  by_cases h1 : k < 64
  · by_cases h2 : k < j
    · simp [h1, h2]
    · simp [h1, h2, hk, show k - j < 64 by omega]
  · by_cases h2 : k - j < 64
    · simp [h1, h2, hk, show k - 64 < j by omega, show ¬ k < j by omega,
        show 64 - j + (k - 64) = k - j by omega]
    · rw [show 64 - j + (k - 64) = k - j by omega,
        BitVec.getLsbD_of_ge lo.toBitVec (k - j) (by omega)]
      simp [h1, h2, hk, show ¬ k - 64 < j by omega, show k - 64 < 64 by omega,
        show ¬ k < j by omega, show k - 64 - j = k - j - 64 by omega]

/-- A word is its nibbles above the lowest, shifted, plus its lowest. -/
theorem eq_shiftLeft_xor_and (z : BitVec 64) : z = ((z >>> 4) <<< 4) ^^^ (z &&& 15) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h4 : i < 4
  · interval_cases i <;> simp
  · have h15 : (15#64)[i] = false := by
      rw [← BitVec.getLsbD_eq_getElem]
      simp [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow (show 15 < 2 ^ i from
        lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 4 ≤ i)))]
    simp [h4, hi, show 4 + (i - 4) = i by omega, h15]

/-- The `xor` of two pairs of words. -/
def xorWords (p q : UInt64 × UInt64) : UInt64 × UInt64 := (p.1 ^^^ q.1, p.2 ^^^ q.2)

/-- A table of the products `n·y`, `n < 2^j`, extended to `n < 2^(j+1)` by `s = y·x^j`: entry
`2^j + n` is entry `n` plus `s`. -/
def tableDouble (t : Array (UInt64 × UInt64)) (s : UInt64 × UInt64) : Array (UInt64 × UInt64) :=
  t ++ t.map (xorWords s)

/-- The products of `y` by the sixteen polynomials of degree below four, as pairs of words: entry
`n` is `n·y` (`mulTable_ok`). -/
def mulTable (y : UInt64) : Array (UInt64 × UInt64) :=
  tableDouble (tableDouble (tableDouble #[(0, 0), (0, y)] (y >>> 63, y <<< 1))
    (y >>> 62, y <<< 2)) (y >>> 61, y <<< 3)

/-- The table `t` holds the products `n·y`, `n < 2^j`. -/
def TableOk (y : UInt64) (t : Array (UInt64 × UInt64)) (j : ℕ) : Prop :=
  t.size = 2 ^ j ∧ ∀ (n : ℕ) (h : n < t.size),
    toPoly (wordsToBitVec t[n]) = toPoly (BitVec.ofNat 64 n) * toPoly y.toBitVec

/-- The word of `2^j + n`, `n < 2^j`, is the word of `n` with bit `j` set. -/
theorem ofNat_two_pow_add {j n : ℕ} (hn : n < 2 ^ j) :
    BitVec.ofNat 64 (2 ^ j + n) = BitVec.ofNat 64 n ^^^ BitVec.ofNat 64 (2 ^ j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ofNat, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and,
    Nat.testBit_two_pow]
  rcases Nat.lt_trichotomy i j with h | h | h
  · rw [Nat.testBit_two_pow_add_gt h]; simp [h.ne']
  · subst h; rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hn]; simp
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 2 ^ j + n < 2 ^ (j + 1))
      (Nat.pow_le_pow_right (by norm_num) h)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) h.le))]
    simp [h.ne]

/-- Doubling a table of the products `n·y`, `n < 2^j`, by `y·x^j` gives those for `n < 2^(j+1)`. -/
theorem tableDouble_ok {y : UInt64} {t : Array (UInt64 × UInt64)} {j : ℕ} (s : UInt64 × UInt64)
    (ht : TableOk y t j) (hj : j < 64) (hs : toPoly (wordsToBitVec s) = X ^ j * toPoly y.toBitVec) :
    TableOk y (tableDouble t s) (j + 1) := by
  obtain ⟨hsize, hent⟩ := ht
  refine ⟨by simp [tableDouble, hsize, Nat.pow_succ]; omega, fun n hn ↦ ?_⟩
  by_cases hlt : n < t.size
  · simp only [tableDouble, Array.getElem_append_left hlt, hent n hlt]
  · obtain ⟨m, rfl⟩ : ∃ m, n = t.size + m := ⟨n - t.size, by omega⟩
    have hm : m < t.size := by simp [tableDouble] at hn; omega
    simp only [tableDouble, Array.getElem_append_right (Nat.not_lt.1 hlt), Array.getElem_map,
      Nat.add_sub_cancel_left]
    rw [xorWords, wordsToBitVec_xor, toPoly_xor, hs, hent m hm, hsize,
      ofNat_two_pow_add (by omega), toPoly_xor,
      show BitVec.ofNat 64 (2 ^ j) = 1 <<< j from by simp [Nat.shiftLeft_eq],
      toPoly_one_shiftLeft _ hj]
    ring

/-- The pair `y·x^j`, `0 < j < 64`. -/
theorem toPoly_shiftedWords (y s t : UInt64) {j : ℕ} (hs : s.toNat = 64 - j) (ht : t.toNat = j)
    (h0 : 0 < j) (h : j < 64) :
    toPoly (wordsToBitVec (y >>> s, y <<< t)) = X ^ j * toPoly y.toBitVec := by
  rw [← zeroExtendTo_shiftLeft' y s t hs ht h0 h,
    toPoly_shiftLeft_no_overflow _ (d := 64)
      (by rw [toNat_zeroExtendTo _ (by omega)]; exact y.toBitVec.isLt) (by omega),
    toPoly_zeroExtendTo _ (by omega), mul_comm]

/-- **The table holds the products `n·y`, `n < 16`.** -/
theorem mulTable_ok (y : UInt64) : TableOk y (mulTable y) 4 := by
  refine tableDouble_ok _ (tableDouble_ok _ (tableDouble_ok _ ?_ (by omega)
    (toPoly_shiftedWords y 63 1 rfl rfl (by omega) (by omega))) (by omega)
    (toPoly_shiftedWords y 62 2 rfl rfl (by omega) (by omega))) (by omega)
    (toPoly_shiftedWords y 61 3 rfl rfl (by omega) (by omega))
  refine ⟨rfl, fun n hn ↦ ?_⟩
  have hn2 : n < 2 := hn
  interval_cases n
  · show toPoly (wordsToBitVec (0, 0)) = _
    rw [show wordsToBitVec (0, 0) = BitVec.ofNat 128 0 from rfl, toPoly_zero_eq_zero,
      toPoly_zero_eq_zero, zero_mul]
  · show toPoly (wordsToBitVec (0, y)) = _
    rw [wordsToBitVec_zero_left, toPoly_zeroExtendTo _ (by omega), toPoly_one_eq_one (by omega),
      one_mul]

/-- `mulTable`, written out: the table as compiled. -/
def mulTableFast (y : UInt64) : Array (UInt64 × UInt64) :=
  let h2 := y >>> 63
  let l2 := y <<< 1
  let h4 := y >>> 62
  let l4 := y <<< 2
  let h8 := y >>> 61
  let l8 := y <<< 3
  let l3 := l2 ^^^ y
  let h6 := h4 ^^^ h2
  let l5 := l4 ^^^ y
  let l6 := l4 ^^^ l2
  let l7 := l4 ^^^ l3
  #[(0, 0), (0, y), (h2, l2), (h2, l3), (h4, l4), (h4, l5), (h6, l6), (h6, l7),
    (h8, l8), (h8, l8 ^^^ y), (h8 ^^^ h2, l8 ^^^ l2), (h8 ^^^ h2, l8 ^^^ l3),
    (h8 ^^^ h4, l8 ^^^ l4), (h8 ^^^ h4, l8 ^^^ l5), (h8 ^^^ h6, l8 ^^^ l6), (h8 ^^^ h6, l8 ^^^ l7)]

/-- `mulTable` compiles as its written-out form. -/
@[csimp] theorem mulTable_eq_mulTableFast : @mulTable = @mulTableFast := by
  funext y
  simp [mulTable, tableDouble, xorWords, mulTableFast]

/-- Horner's rule on the nibbles of `x` below nibble `k`, `s` being `4·k`: the accumulator
`(hi, lo)` shifted by four bits, plus the table's entry for the next nibble. -/
def clmulNibbles (x : UInt64) (t : Array (UInt64 × UInt64)) :
    ℕ → UInt64 → UInt64 → UInt64 → UInt64 × UInt64
  | 0, _, hi, lo => (hi, lo)
  | k + 1, s, hi, lo =>
    let s := s - 4
    let e := t[((x >>> s) &&& 15).toNat]!
    clmulNibbles x t k s ((hi <<< 4) ^^^ (lo >>> 60) ^^^ e.1) ((lo <<< 4) ^^^ e.2)

/-- **Horner's rule**: from an accumulator holding the product of `y` by the nibbles of `x` from
nibble `k` on, `clmulNibbles` gives the product of `y` by `x`. -/
theorem toPoly_clmulNibbles (x y : UInt64) {t : Array (UInt64 × UInt64)} (ht : TableOk y t 4) :
    ∀ (k : ℕ) (s hi lo : UInt64), k ≤ 16 → s.toNat = 4 * k →
      toPoly (wordsToBitVec (hi, lo)) = toPoly (x.toBitVec >>> (4 * k)) * toPoly y.toBitVec →
      toPoly (wordsToBitVec (clmulNibbles x t k s hi lo)) = toPoly x.toBitVec * toPoly y.toBitVec
  | 0, _, hi, lo, _, _, h => by simpa [clmulNibbles] using h
  | k + 1, s, hi, lo, hk, hs, h => by
    have hs4 : (s - 4).toNat = 4 * k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega)), hs]; simp; omega
    rw [clmulNibbles]
    apply toPoly_clmulNibbles x y ht k _ _ _ (by omega) hs4
    obtain ⟨hsize, hent⟩ := ht
    have hk4 : 4 * k < 64 := by omega
    have hnib : ((x >>> (s - 4)) &&& 15).toBitVec = (x.toBitVec >>> (4 * k)) &&& 15 := by
      rw [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq',
        BitVec.toNat_umod, UInt64.toNat_toBitVec, hs4]
      simp [Nat.mod_eq_of_lt hk4]
    have hlt : ((x >>> (s - 4)) &&& 15).toNat < t.size := by
      rw [hsize, UInt64.toNat_and]
      exact lt_of_le_of_lt Nat.and_le_right (by decide)
    have hofNat : BitVec.ofNat 64 ((x >>> (s - 4)) &&& 15).toNat =
        (x.toBitVec >>> (4 * k)) &&& 15 := by
      rw [← hnib, ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [getElem!_pos t _ hlt, wordsToBitVec_xor, wordsToBitVec_shiftLeft hi lo 60 4 (j := 4) rfl rfl
      (by omega) (by omega), toPoly_xor, hent _ hlt, hofNat]
    have hz : (x.toBitVec >>> (4 * (k + 1))).toNat < 2 ^ 60 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]
      exact lt_of_lt_of_le x.toBitVec.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hW : (wordsToBitVec (hi, lo)).toNat < 2 ^ 124 := by
      apply BitVec_lt_two_pow_of_toPoly_degree_lt
      rw [h]
      exact degree_mul_lt (toPoly_degree_of_lt_two_pow _ hz)
        (toPoly_degree_of_lt_two_pow _ y.toBitVec.isLt)
    have hsplit := congrArg toPoly (eq_shiftLeft_xor_and (x.toBitVec >>> (4 * k)))
    rw [toPoly_xor, ← BitVec.shiftRight_add, show 4 * k + 4 = 4 * (k + 1) by ring,
      toPoly_shiftLeft_no_overflow _ hz (by omega)] at hsplit
    rw [toPoly_shiftLeft_no_overflow _ hW (by omega), h, hsplit]
    ring

/-- The carry-less product of `x` and `y`, as a pair of words, `x` read four bits at a time from
its highest nonzero byte, halfword or word on. -/
def clmulFrom (x y : UInt64) : UInt64 × UInt64 :=
  let t := mulTable y
  if x >>> 8 = 0 then clmulNibbles x t 2 8 0 0
  else if x >>> 16 = 0 then clmulNibbles x t 4 16 0 0
  else if x >>> 32 = 0 then clmulNibbles x t 8 32 0 0
  else clmulNibbles x t 16 64 0 0

/-- Horner's rule from the empty accumulator, at a nibble above which `x` is zero. -/
theorem toPoly_clmulNibbles_zero (x y s : UInt64) {k : ℕ} (hk : k ≤ 16) (hs : s.toNat = 4 * k)
    (hx : x.toBitVec >>> (4 * k) = 0) :
    toPoly (wordsToBitVec (clmulNibbles x (mulTable y) k s 0 0)) =
      toPoly x.toBitVec * toPoly y.toBitVec := by
  apply toPoly_clmulNibbles x y (mulTable_ok y) k s 0 0 hk hs
  rw [hx, show wordsToBitVec (0, 0) = 0 from rfl]
  simp [toPoly_zero_eq_zero]

/-- A word whose shift by `n < 64` is zero has its bit vector's shift zero. -/
theorem toBitVec_ushiftRight_eq_zero {x n : UInt64} (h : x >>> n = 0) (hn : n.toNat < 64) :
    x.toBitVec >>> n.toNat = 0 := by
  apply BitVec.eq_of_toNat_eq
  have := congrArg UInt64.toNat h
  simp [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hn] at this
  simpa using this

/-- `clmulFrom x y` is the product of `x` and `y`. -/
theorem toPoly_clmulFrom (x y : UInt64) :
    toPoly (wordsToBitVec (clmulFrom x y)) = toPoly x.toBitVec * toPoly y.toBitVec := by
  rw [clmulFrom]
  split_ifs with h8 h16 h32
  · exact toPoly_clmulNibbles_zero x y 8 (by omega) rfl
      (toBitVec_ushiftRight_eq_zero h8 (by decide))
  · exact toPoly_clmulNibbles_zero x y 16 (by omega) rfl
      (toBitVec_ushiftRight_eq_zero h16 (by decide))
  · exact toPoly_clmulNibbles_zero x y 32 (by omega) rfl
      (toBitVec_ushiftRight_eq_zero h32 (by decide))
  · refine toPoly_clmulNibbles_zero x y 64 (by omega) rfl (BitVec.eq_of_toNat_eq ?_)
    simp [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt x.toNat_lt_size]

/-- The carry-less product is commutative. -/
theorem carryLessMul_comm (x y : BitVec 64) :
    carryLessMul (w := 128) x y = carryLessMul (w := 128) y x :=
  bitVec_toPoly_injective (by
    rw [toPoly_carryLessMul _ _ (by omega), toPoly_carryLessMul _ _ (by omega), mul_comm])

/-- The product by a factor `x` of at most one bit, `0` or `1`, is `y` masked by `x`. -/
theorem mulShift_of_le_one {x : UInt64} (y : UInt64) (h : x >>> 1 = 0) :
    mulShift x 0 y 0 0 = y &&& (0 - x) := by
  have hx : x.toNat < 2 := by
    have := congrArg UInt64.toNat h
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] at this
    omega
  obtain h0 | h1 : x = 0 ∨ x = 1 := by
    rcases (show x.toNat = 0 ∨ x.toNat = 1 by omega) with h' | h'
    · exact .inl (UInt64.toNat_inj.mp h')
    · exact .inr (UInt64.toNat_inj.mp h')
  · subst h0
    rw [mulShift, ite_eq_left rfl]
    simp [reduceWords, tailLow, tailHigh]
  · subst h1
    rw [mulShift, ite_eq_right (by decide), mulShift, ite_eq_left (by decide),
      show (1 : UInt64) &&& 1 = 1 by decide]
    simp [reduceWords, tailLow, tailHigh]

/-- The product of two words of `K`, reduced, `x` the smaller: `y` masked if `x` is `0` or `1`, a
bit at a time if `x` has at most four bits, which the table would not repay, else four bits at a
time. -/
@[inline] def mulOrdered (x y : UInt64) : UInt64 :=
  if x >>> 1 = 0 then y &&& (0 - x)
  else if x >>> 4 = 0 then mulShift x 0 y 0 0
  else
    let w := clmulFrom x y
    reduceWords w.1 w.2

/-- **`mulOrdered` is the reduced carry-less product.** -/
theorem toBitVec_mulOrdered (x y : UInt64) :
    (mulOrdered x y).toBitVec = reduce (carryLessMul (w := 128) x.toBitVec y.toBitVec) := by
  have hshift : (mulShift x 0 y 0 0).toBitVec =
      reduce (carryLessMul (w := 128) x.toBitVec y.toBitVec) :=
    (congrArg BF64.toBitVec (mul_eq_mulShift (ofBitVec x.toBitVec) (ofBitVec y.toBitVec))).symm
  rw [mulOrdered]
  split_ifs with h1 h4
  · rw [← mulShift_of_le_one y h1, hshift]
  · exact hshift
  · rw [reduceWords_eq, Prod.mk.eta]
    congr 1
    apply bitVec_toPoly_injective
    rw [toPoly_clmulFrom, toPoly_carryLessMul _ _ (by omega)]

/-- The product of two words of `K`, reduced. -/
@[inline] def mulNibbles (x y : UInt64) : UInt64 :=
  if x ≤ y then mulOrdered x y else mulOrdered y x

/-- The product of two field elements on words. -/
def mulWords (a b : BF64) : BF64 :=
  ofBitVec (mulNibbles (UInt64.ofBitVec a.toBitVec) (UInt64.ofBitVec b.toBitVec)).toBitVec

/-- **The word-level product is `BF64.mul`**, and compiles in its place. -/
@[csimp] theorem mul_eq_mulWords : @mul = @mulWords := by
  funext a b
  rw [mulWords, mulNibbles]
  split
  · rw [toBitVec_mulOrdered]
    rfl
  · rw [toBitVec_mulOrdered, carryLessMul_comm]
    rfl

/-! ## The instances, compiled with the word-level product

CompPoly's instances and its inverse were compiled before `mul_eq_mulWords` existed and call the
bit-vector product. Each declaration below is the CompPoly one restated, so that it is compiled
here, and the lemma equating them, by `rfl` (an induction for the recursive `powTwoPow`),
compiles the CompPoly one as the restatement wherever it is visible. -/

/-- `BF64.instMul`, restated. -/
@[instance_reducible] def instMulWords : Mul BF64 := ⟨mul⟩

/-- `BF64.instMul` compiles as its restatement. -/
@[csimp] theorem instMul_eq_instMulWords : @instMul = @instMulWords := rfl

/-- `BF64.powTwoPow`, restated. -/
def powTwoPowWords (a : BF64) : ℕ → BF64
  | 0 => a
  | n + 1 => powTwoPowWords (a * a) n

/-- `BF64.powTwoPow` compiles as its restatement. -/
@[csimp] theorem powTwoPow_eq_powTwoPowWords : @powTwoPow = @powTwoPowWords := by
  funext a k
  induction k generalizing a with
  | zero => rfl
  | succ n ih => exact ih (a * a)

/-- `BF64.invItohTsujii`, restated. -/
def invWords (a : BF64) : BF64 :=
  if a = 0 then 0 else
    let u1 := a
    let u2 := powTwoPow u1 1 * u1
    let u3 := powTwoPow u2 1 * u1
    let u6 := powTwoPow u3 3 * u3
    let u7 := powTwoPow u6 1 * u1
    let u14 := powTwoPow u7 7 * u7
    let u15 := powTwoPow u14 1 * u1
    let u30 := powTwoPow u15 15 * u15
    let u31 := powTwoPow u30 1 * u1
    let u62 := powTwoPow u31 31 * u31
    let u63 := powTwoPow u62 1 * u1
    u63 * u63

/-- `BF64.invItohTsujii` compiles as its restatement. -/
@[csimp] theorem invItohTsujii_eq_invWords : @invItohTsujii = @invWords := rfl

/-- `BF64.instInv`, restated. -/
@[instance_reducible] def instInvWords : Inv BF64 := ⟨invItohTsujii⟩

/-- `BF64.instInv` compiles as its restatement. -/
@[csimp] theorem instInv_eq_instInvWords : @instInv = @instInvWords := rfl

/-- `BF64.instCommRing`, restated: its product is `BF64.instMul`. -/
@[instance_reducible] def instCommRingWords : CommRing BF64 :=
  { instCommRing with toMul := instMul }

/-- `BF64.instCommRing` compiles as its restatement. -/
@[csimp] theorem instCommRing_eq_instCommRingWords : @instCommRing = @instCommRingWords := rfl

/-- `BF64.instField`, restated: its ring is `BF64.instCommRing` and its inverse
`BF64.invItohTsujii`. -/
@[instance_reducible] def instFieldWords : Field BF64 :=
  { instField with
    toCommRing := instCommRing
    inv := invItohTsujii
    div := fun a b ↦ a * invItohTsujii b }

/-- `BF64.instField` compiles as its restatement. -/
@[csimp] theorem instField_eq_instFieldWords : @instField = @instFieldWords := rfl

end

end BF64
