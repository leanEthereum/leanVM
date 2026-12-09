module

public import XmssSecurity.SigningFailure.Digits
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Counting failed randomizer searches

The fraction of valid digests controls the miss probability when a search samples fresh outputs
without replacement. A search takes at most `2^32` trials. A public parameter, root, leaf, message and
starting randomizer identify a search using `144 + 144 + 32 + 288 + 144 = 752` bits.
-/

public section

open HashSig (Digest)

namespace LeanXmss.SigningFailure

/-- The all-miss factor for a fixed search of the entire randomizer window. -/
theorem miss_fraction_pow_le :
    (1 - (Nat.card {d : Digest // Codeword.Valid d} : ℝ) / 2 ^ 144) ^ randomizerAttemptLimit ≤
      (1 / 2 : ℝ) ^ 47679 := by
  rw [Codeword.card_valid]
  let p : ℝ := 171599407929672932648141304823101934536 / 2 ^ 144
  change (1 - p) ^ (2 ^ 32 : ℕ) ≤ (1 / 2 : ℝ) ^ 47679
  have hnonneg : 0 ≤ 1 - p := by norm_num [p]
  have hpow := pow_le_pow_left₀ hnonneg (Real.one_sub_le_exp_neg p) (2 ^ 32 : ℕ)
  have half : (1 / 2 : ℝ) ^ 47679 = Real.exp (((47679 : ℕ) : ℝ) * -Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  rw [half]
  refine hpow.trans ?_
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hlog := Real.log_two_lt_d9
  norm_num [p]
  linarith

/-- Summing the fixed-search bound over all parameter, root, leaf, message and randomizer choices. -/
theorem search_union_factor_le :
    (2 : ℝ) ^ 752 *
        (1 - (Nat.card {d : Digest // Codeword.Valid d} : ℝ) / 2 ^ 144) ^ randomizerAttemptLimit ≤
      (1 / 2 : ℝ) ^ 46927 := by
  apply (mul_le_mul_of_nonneg_left miss_fraction_pow_le (by positivity : (0 : ℝ) ≤ 2 ^ 752)).trans
  rw [show 47679 = 752 + 46927 by decide, pow_add, ← mul_assoc, ← mul_pow]
  simp

end LeanXmss.SigningFailure
