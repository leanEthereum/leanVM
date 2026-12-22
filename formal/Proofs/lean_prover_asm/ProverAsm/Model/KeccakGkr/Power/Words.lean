module

public import ProverAsm.Model.KeccakGkr.Power.Bits
import Mathlib.Tactic.LinearCombination

/-!
# Binary polynomials by words

`power.rs` and `basis.rs` hold a binary polynomial as `u64` words, word `k` its coefficients
`64k, …, 64k + 63`. This module gives such a polynomial's value at a point `x` of a commutative ring of
characteristic two (`wordsAt`; `PolyEval::eval` at `x = s`) and `basis::add_mul`, the carry-less product accumulated word by
word, and proves that `add_mul` adds the product of the values.
-/

namespace ProverAsm.Model.KeccakGkr.Power

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr.Layer (mulWide)
open ProverAsm.Model.KeccakGkr.Eval (clmul_lt)

@[expose] public section

variable {R : Type} [CommRing R]

/-! ## The model -/

/-- `PolyEval::eval` on `n` words: `Σ_{k < n} s^(64k)·w_k(s)`. -/
def wordsAt (n : Nat) (w : Nat → Nat) (s : R) : R :=
  ∑ k ∈ Finset.range n, s ^ (64 * k) * bitsAt 64 (w k) s

/-- The first `n` words are `u64`s. -/
def Words (n : Nat) (w : Nat → Nat) : Prop := ∀ k < n, w k < 2 ^ 64

/-- `acc[i] ^= x`. -/
def xorAt (acc : Nat → Nat) (i x : Nat) : Nat → Nat := Function.update acc i (acc i ^^^ x)

/-- `basis::add_mul`: `acc += a·b` on `A` and `B` words, each word product's low word added at
`i + k` and its high word at `i + k + 1`. -/
def addMul (A B : Nat) (a b : Nat → Nat) (acc : Nat → Nat) : Nat → Nat :=
  (List.range A).foldl (fun acc i ↦ (List.range B).foldl (fun acc k ↦
    let p := mulWide (a i) (b k)
    xorAt (xorAt acc (i + k) (p % 2 ^ 64)) (i + k + 1) (p >>> 64)) acc) acc

/-! ## Values -/

theorem wordsAt_succ (n : Nat) (w : Nat → Nat) (s : R) :
    wordsAt (n + 1) w s = wordsAt n w s + s ^ (64 * n) * bitsAt 64 (w n) s := by
  simp only [wordsAt, Finset.sum_range_succ]

theorem wordsAt_zero (w : Nat → Nat) (s : R) : wordsAt 0 w s = 0 := by
  simp [wordsAt]

theorem wordsAt_one (w : Nat → Nat) (s : R) : wordsAt 1 w s = bitsAt 64 (w 0) s := by
  rw [wordsAt_succ, wordsAt_zero]; simp

theorem wordsAt_zero_words (n : Nat) (s : R) : wordsAt n (fun _ ↦ 0) s = 0 := by
  simp [wordsAt, bitsAt_zero_poly]

/-- The value reads only the first `n` words. -/
theorem wordsAt_congr {n : Nat} {v w : Nat → Nat} (h : ∀ k < n, v k = w k) (s : R) :
    wordsAt n v s = wordsAt n w s := by
  simp only [wordsAt]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [h k (Finset.mem_range.mp hk)]

/-- A sum (`xor`) word by word is the sum of the values. -/
theorem wordsAt_xor [CharP R 2] (n : Nat) (v w : Nat → Nat) (s : R) :
    wordsAt n (fun k ↦ v k ^^^ w k) s = wordsAt n v s + wordsAt n w s := by
  simp only [wordsAt, bitsAt_xor, mul_add, Finset.sum_add_distrib]

/-- `acc[i] ^= x` adds `x` at word `i`. -/
theorem wordsAt_xorAt [CharP R 2] {n i : Nat} (hi : i < n) (acc : Nat → Nat) (x : Nat) (s : R) :
    wordsAt n (xorAt acc i x) s = wordsAt n acc s + s ^ (64 * i) * bitsAt 64 x s := by
  have hterm : ∀ k, s ^ (64 * k) * bitsAt 64 (xorAt acc i x k) s =
      s ^ (64 * k) * bitsAt 64 (acc k) s + if k = i then s ^ (64 * i) * bitsAt 64 x s else 0 := by
    intro k
    by_cases hk : k = i
    · subst hk
      simp [xorAt, bitsAt_xor, mul_add]
    · simp [xorAt, hk]
  simp only [wordsAt, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_range, hi, ite_true]

/-- A word past the first `n` changes nothing. -/
theorem wordsAt_xorAt_of_le {n i : Nat} (hi : n ≤ i) (acc : Nat → Nat) (x : Nat) (s : R) :
    wordsAt n (xorAt acc i x) s = wordsAt n acc s :=
  wordsAt_congr (fun k hk ↦ Function.update_of_ne (by omega) _ _) s

/-- A product of two words, its low word plus `x^64` times its high word, at `s`. -/
theorem bitsAt_mulWide [CharP R 2] {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (s : R) :
    bitsAt 64 (mulWide a b % 2 ^ 64) s + s ^ 64 * bitsAt 64 (mulWide a b >>> 64) s =
      bitsAt 64 a s * bitsAt 64 b s := by
  rw [← bitsAt_split, mulWide, bitsAt_clmul 64 64 ha hb]

/-- The high word of a product of two words is a word. -/
theorem mulWide_shiftRight_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    mulWide a b >>> 64 < 2 ^ 64 := by
  have h : clmul 64 a b < 2 ^ (64 + 64 - 1) := clmul_lt 64 (by decide) ha hb
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le h (by norm_num))

/-- One step of `add_mul`: word `i` of `a` times word `k` of `b`. -/
private theorem wordsAt_addMul_step [CharP R 2] {N i k : Nat} (hN : i + k + 1 < N) {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (acc : Nat → Nat) (s : R) :
    wordsAt N (xorAt (xorAt acc (i + k) (mulWide a b % 2 ^ 64)) (i + k + 1)
        (mulWide a b >>> 64)) s =
      wordsAt N acc s + s ^ (64 * i) * bitsAt 64 a s * (s ^ (64 * k) * bitsAt 64 b s) := by
  rw [wordsAt_xorAt hN, wordsAt_xorAt (i := i + k) (by omega), add_assoc]
  linear_combination s ^ (64 * (i + k)) * bitsAt_mulWide ha hb s

/-- **`add_mul` adds the product**: `acc + a·b`, on `A` and `B` words into `N ≥ A + B`. -/
theorem wordsAt_addMul [CharP R 2] {N A B : Nat} (hN : A + B ≤ N) {a b : Nat → Nat} (ha : Words A a)
    (hb : Words B b) (acc : Nat → Nat) (s : R) :
    wordsAt N (addMul A B a b acc) s = wordsAt N acc s + wordsAt A a s * wordsAt B b s := by
  have inner : ∀ i < A, ∀ m ≤ B, ∀ acc : Nat → Nat,
      wordsAt N ((List.range m).foldl (fun acc k ↦
        xorAt (xorAt acc (i + k) (mulWide (a i) (b k) % 2 ^ 64)) (i + k + 1)
          (mulWide (a i) (b k) >>> 64)) acc) s =
        wordsAt N acc s + s ^ (64 * i) * bitsAt 64 (a i) s * wordsAt m b s := by
    intro i hi m
    induction m with
    | zero => intro _ acc; rw [wordsAt_zero]; simp
    | succ m ih =>
      intro hm acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        wordsAt_addMul_step (by omega) (ha i hi) (hb m (by omega)), ih (by omega), wordsAt_succ]
      ring
  have outer : ∀ m ≤ A, ∀ acc : Nat → Nat,
      wordsAt N ((List.range m).foldl (fun acc i ↦ (List.range B).foldl (fun acc k ↦
        xorAt (xorAt acc (i + k) (mulWide (a i) (b k) % 2 ^ 64)) (i + k + 1)
          (mulWide (a i) (b k) >>> 64)) acc) acc) s =
        wordsAt N acc s + wordsAt m a s * wordsAt B b s := by
    intro m
    induction m with
    | zero => intro _ acc; rw [wordsAt_zero]; simp
    | succ m ih =>
      intro hm acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        inner m (by omega) B le_rfl, ih (by omega), wordsAt_succ]
      ring
  exact outer A le_rfl acc

/-- `add_mul` keeps words words. -/
theorem words_addMul {N A B : Nat} {a b : Nat → Nat} (ha : Words A a) (hb : Words B b)
    {acc : Nat → Nat} (hacc : Words N acc) : Words N (addMul A B a b acc) := by
  have hxor : ∀ {acc : Nat → Nat} {i x : Nat}, Words N acc → x < 2 ^ 64 →
      Words N (xorAt acc i x) := by
    intro acc i x hacc hx k hk
    by_cases h : k = i
    · subst h; simp only [xorAt, Function.update_self]; exact Nat.xor_lt_two_pow (hacc k hk) hx
    · rw [xorAt, Function.update_of_ne h]; exact hacc k hk
  have inner : ∀ i < A, ∀ m ≤ B, ∀ acc : Nat → Nat, Words N acc →
      Words N ((List.range m).foldl (fun acc k ↦
        xorAt (xorAt acc (i + k) (mulWide (a i) (b k) % 2 ^ 64)) (i + k + 1)
          (mulWide (a i) (b k) >>> 64)) acc) := by
    intro i hi m
    induction m with
    | zero => intro _ acc h; exact h
    | succ m ih =>
      intro hm acc h
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hxor (hxor (ih (by omega) acc h) (Nat.mod_lt _ (by decide)))
        (mulWide_shiftRight_lt (ha i hi) (hb m (by omega)))
  have outer : ∀ m ≤ A, ∀ acc : Nat → Nat, Words N acc →
      Words N ((List.range m).foldl (fun acc i ↦ (List.range B).foldl (fun acc k ↦
        xorAt (xorAt acc (i + k) (mulWide (a i) (b k) % 2 ^ 64)) (i + k + 1)
          (mulWide (a i) (b k) >>> 64)) acc) acc) := by
    intro m
    induction m with
    | zero => intro _ acc h; exact h
    | succ m ih =>
      intro hm acc h
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact inner m (by omega) B le_rfl _ (ih (by omega) acc h)
  exact outer A le_rfl acc hacc

end

end ProverAsm.Model.KeccakGkr.Power
