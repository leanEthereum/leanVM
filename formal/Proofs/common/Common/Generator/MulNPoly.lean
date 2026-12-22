/-
  Common.Generator.MulNPoly (a copy of lean_vm's `LeanVM.Parameters.MulNPoly`)

  Integers as polynomials over `ℕ` evaluated at `256`, and the carry-less product's bits as their
  columns' parities.
-/

module

public import Common.Generator.MulNBits
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.Ring

/-!
# `mulN`'s product as polynomials

`spreadN x` is `bitsPoly x` evaluated at `256` (`spreadN_eq`), each coefficient a digit
(`testBit_eval`), so bit `k` of `clmulN a b` is the parity of the product's coefficient `k`
(`testBit_clmulN`). -/

namespace LeanVM.Parameters

open Polynomial

@[expose] public section

/-! ## Integers as polynomials evaluated at `256` -/

/-- The bits `i < 64` of `x`, a polynomial over `ℕ`. -/
noncomputable def bitsPoly (x : ℕ) : ℕ[X] :=
  ∑ i ∈ (Finset.range 64).filter (fun i ↦ x.testBit i = true), X ^ i

theorem coeff_bitsPoly (x q : ℕ) :
    (bitsPoly x).coeff q = if q < 64 ∧ x.testBit q = true then 1 else 0 := by
  simp [bitsPoly, coeff_X_pow, Finset.sum_ite_eq]

/-- Digit `q` in base `256` of `p` evaluated at `256` is `p`'s coefficient, when every coefficient
is a digit. -/
theorem eval_digit :
    ∀ (q : ℕ) (p : ℕ[X]), (∀ i, p.coeff i < 256) → p.eval 256 / 256 ^ q % 256 = p.coeff q
  | q, p, hp => by
    have he : p.eval 256 = p.coeff 0 + 256 * (divX p).eval 256 := by
      conv_lhs => rw [← divX_mul_X_add p]
      simp only [eval_add, eval_mul, eval_X, eval_C]
      ring
    cases q with
    | zero => rw [pow_zero, Nat.div_one, he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hp 0)]
    | succ q =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, he, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (hp 0), Nat.zero_add,
        eval_digit q (divX p) (fun i ↦ by rw [coeff_divX]; exact hp _), coeff_divX]

theorem testBit_eval {p : ℕ[X]} (hp : ∀ i, p.coeff i < 256) (q r : ℕ) (hr : r < 8) :
    (p.eval 256).testBit (8 * q + r) = (p.coeff q).testBit r := by
  rw [← eval_digit q p hp, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.mul_comm 8 q, Nat.add_comm r]
  simp [hr]

theorem spreadN_eq {x : ℕ} (hx : x < 2 ^ 64) : spreadN x = (bitsPoly x).eval 256 := by
  have hc : ∀ i, (bitsPoly x).coeff i < 256 := fun i ↦ by rw [coeff_bitsPoly]; split_ifs <;> omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [spreadN_bits hx, ← Nat.div_add_mod j 8, testBit_eval hc _ _ (Nat.mod_lt _ (by omega)),
    coeff_bitsPoly]
  by_cases hr : j % 8 = 0
  · rw [hr]
    by_cases hq : j / 8 < 64 ∧ x.testBit (j / 8) = true
    · simp [hq, show 8 * (j / 8) < 512 by omega]
    · simp only [hq, ite_false, Nat.zero_testBit, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h64 : j / 8 < 64
      · exact Or.inr (by simpa [h64] using hq)
      · exact Or.inl (by omega)
  · have h1 : ∀ c : ℕ, c ≤ 1 → c.testBit (j % 8) = false := fun c hc ↦
      Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (by omega : c < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h1 _ (by split_ifs <;> omega)]
    simp [hr]

theorem coeff_bitsPoly_mul_of_le (a b : ℕ) {k : ℕ} (hk : 127 ≤ k) :
    (bitsPoly a * bitsPoly b).coeff k = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  rw [coeff_bitsPoly, coeff_bitsPoly]
  split_ifs <;> omega

/-- A column of the product counts at most `127` products of bits. -/
theorem coeff_bitsPoly_mul_lt (a b k : ℕ) : (bitsPoly a * bitsPoly b).coeff k < 256 := by
  by_cases hk : 127 ≤ k
  · rw [coeff_bitsPoly_mul_of_le a b hk]
    omega
  rw [coeff_mul]
  calc ∑ x ∈ Finset.antidiagonal k, (bitsPoly a).coeff x.1 * (bitsPoly b).coeff x.2
      ≤ ∑ _x ∈ Finset.antidiagonal k, 1 * 1 := Finset.sum_le_sum fun x _ ↦ Nat.mul_le_mul
        (by rw [coeff_bitsPoly]; split_ifs <;> omega) (by rw [coeff_bitsPoly]; split_ifs <;> omega)
    _ = k + 1 := by simp
    _ < 256 := by omega

/-- Bit `k` of the carry-less product is the parity of column `k` of the spread product. -/
theorem testBit_clmulN (a b k : ℕ) :
    (clmulN a b).testBit k =
      decide ((bitsPoly (a % w64) * bitsPoly (b % w64)).coeff k % 2 = 1) := by
  show (packN (spreadN (a % w64) * spreadN (b % w64))).testBit k = _
  rw [packN_bits, spreadN_eq (mod_w64_lt a), spreadN_eq (mod_w64_lt b), ← Polynomial.eval_mul]
  by_cases hk : k < 128
  · have h := testBit_eval (coeff_bitsPoly_mul_lt (a % w64) (b % w64)) k 0 (by omega)
    rw [Nat.add_zero, Nat.testBit_zero] at h
    rw [h]
    simp [hk]
  · simp [hk, coeff_bitsPoly_mul_of_le _ _ (show 127 ≤ k by omega)]

end

end LeanVM.Parameters
