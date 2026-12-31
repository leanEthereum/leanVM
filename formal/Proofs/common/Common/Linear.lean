module

public import Mathlib.Basic.ENNReal.Inv

@[expose] public section

/-!
# A quadratic transfer term, linear under a query cap

The random-permutation transfers and the sponge's indifferentiability cost `q² / 2^n` for `q`
permutation calls, with `n` about `508`. Under a cap `q ≤ 2^k` this is at most `q · 2^-(n - k)`, a
term linear in `q` (`sq_div_le_mul_inv_pow`, with `n = k + e`).
-/

open scoped ENNReal

namespace Common

/-- **A quadratic term, linear under a cap**: for `q ≤ 2^k`, `q² / 2^(k + e) ≤ q · 2^-e`. -/
theorem sq_div_le_mul_inv_pow {q k : ℕ} (e : ℕ) (hq : q ≤ 2 ^ k) :
    (q : ℝ≥0∞) ^ 2 / 2 ^ (k + e) ≤ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ e := by
  have hq' : (q : ℝ≥0∞) ≤ 2 ^ k := by exact_mod_cast hq
  have h2k : (2 : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2k' : (2 : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  calc (q : ℝ≥0∞) ^ 2 / 2 ^ (k + e) ≤ (q : ℝ≥0∞) * 2 ^ k / (2 ^ e * 2 ^ k) := by
        rw [pow_two, pow_add, mul_comm ((2 : ℝ≥0∞) ^ k) ((2 : ℝ≥0∞) ^ e)]
        gcongr
    _ = (q : ℝ≥0∞) / 2 ^ e := ENNReal.mul_div_mul_right _ _ h2k h2k'
    _ = (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ e := by rw [div_eq_mul_inv, ENNReal.inv_pow]

/-- `2^a · 2^-(a + b) = 2^-b`. -/
theorem two_pow_mul_inv_pow (a b : ℕ) :
    (2 : ℝ≥0∞) ^ a * (2 : ℝ≥0∞)⁻¹ ^ (a + b) = (2 : ℝ≥0∞)⁻¹ ^ b := by
  rw [pow_add, ← mul_assoc, ← mul_pow,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]

/-- `2^-b ≤ 2^-a` for `a ≤ b`. -/
theorem inv_two_pow_le_of_le {a b : ℕ} (h : a ≤ b) : (2 : ℝ≥0∞)⁻¹ ^ b ≤ (2 : ℝ≥0∞)⁻¹ ^ a :=
  pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two) h

/-- Two equal powers of `2⁻¹` add to the next. -/
theorem inv_two_pow_add_self (n : ℕ) :
    (2 : ℝ≥0∞)⁻¹ ^ (n + 1) + (2 : ℝ≥0∞)⁻¹ ^ (n + 1) = (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

/-- `1 ≤ x · 2^-b` once `2^b ≤ x`: a bound past one, which every probability meets. -/
theorem one_le_mul_inv_two_pow {x : ℝ≥0∞} {b : ℕ} (h : (2 : ℝ≥0∞) ^ b ≤ x) :
    1 ≤ x * (2 : ℝ≥0∞)⁻¹ ^ b :=
  calc (1 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ b * (2 : ℝ≥0∞)⁻¹ ^ b := by
        rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
    _ ≤ x * (2 : ℝ≥0∞)⁻¹ ^ b := mul_le_mul_left h _

end Common
