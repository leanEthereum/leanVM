module

public import Zkvm.ExperimentVcv
public import Spec.Zkvm.LeanVm
public import Security.LeanVm
public import Security.Snark
public import Theory.Zkvm.CompletenessChoice
import Common.Linear

@[expose] public section

/-!
# The completeness bound

`completenessBoundVcv` (`leanvm/Security/LeanVm.lean`) is at most `2^-256` at `Q = 0`
(`RpmVcv.completenessBound_zero_le`), the bound of `LeanVM.AdaptiveCompleteness` on a statement fixed
in advance (`LeanVM.completeness_fixed`, `leanvm/Proofs/executable/Executable/Prover/Complete/Fixed.lean`), and
below `1` for `Q ≤ 2^252` (`RpmVcv.completenessBound_lt_one`).
-/

open scoped ENNReal

namespace LeanVM.RpmVcv

open Common (two_pow_mul_inv_pow inv_two_pow_le_of_le inv_two_pow_add_self)

/-- The bound where `Q + 2^52 ≤ 2^a` and `Q + 2^82 ≤ 2^b`: at most
`2^-(320 - a) + 2^-(508 - 2b)`. -/
private theorem completenessBound_le_of {Q a b : ℕ} (ha : Q + 2 ^ 52 ≤ 2 ^ a)
    (ha' : a ≤ 320) (hb : Q + 2 ^ 82 ≤ 2 ^ b) (hb' : 2 * b ≤ 508) :
    completenessBoundVcv Q ≤ (2 : ℝ≥0∞)⁻¹ ^ (320 - a) + (2 : ℝ≥0∞)⁻¹ ^ (508 - 2 * b) := by
  have ha2 : (Q + 2 ^ 52 : ℝ≥0∞) ≤ 2 ^ a := by exact_mod_cast ha
  have hb2 : (Q + 2 ^ 82 : ℝ≥0∞) ≤ 2 ^ b := by exact_mod_cast hb
  calc completenessBoundVcv Q
      ≤ (2 : ℝ≥0∞) ^ a * (2 : ℝ≥0∞)⁻¹ ^ 320 + ((2 : ℝ≥0∞) ^ b) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508 := by
        unfold completenessBoundVcv
        gcongr
    _ = (2 : ℝ≥0∞)⁻¹ ^ (320 - a) + (2 : ℝ≥0∞)⁻¹ ^ (508 - 2 * b) := by
        rw [← pow_mul, mul_comm b 2, ← two_pow_mul_inv_pow a (320 - a), Nat.add_sub_cancel' ha',
          ← two_pow_mul_inv_pow (2 * b) (508 - 2 * b), Nat.add_sub_cancel' hb']

/-- **The bound is at most `2^-256` at `Q = 0`.** -/
theorem completenessBound_zero_le : completenessBoundVcv 0 ≤ (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  refine (completenessBound_le_of (a := 52) (b := 82) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).trans ?_
  calc (2 : ℝ≥0∞)⁻¹ ^ (320 - 52) + (2 : ℝ≥0∞)⁻¹ ^ (508 - 2 * 82)
      ≤ (2 : ℝ≥0∞)⁻¹ ^ 257 + (2 : ℝ≥0∞)⁻¹ ^ 257 :=
        add_le_add (inv_two_pow_le_of_le (by norm_num)) (inv_two_pow_le_of_le (by norm_num))
    _ = (2 : ℝ≥0∞)⁻¹ ^ 256 := inv_two_pow_add_self 256

/-- **The bound is below `1` for `Q ≤ 2^252`.** -/
theorem completenessBound_lt_one {Q : ℕ} (hQ : Q ≤ 2 ^ 252) :
    completenessBoundVcv Q < 1 := by
  have h : ∀ k ≤ 252, Q + 2 ^ k ≤ 2 ^ 253 := fun k hk ↦ by
    rw [pow_succ, mul_two]
    exact Nat.add_le_add hQ (Nat.pow_le_pow_right two_pos hk)
  refine (completenessBound_le_of (h 52 (by norm_num)) (by norm_num) (h 82 (by norm_num))
    (by norm_num)).trans_lt ?_
  calc (2 : ℝ≥0∞)⁻¹ ^ (320 - 253) + (2 : ℝ≥0∞)⁻¹ ^ (508 - 2 * 253)
      ≤ (2 : ℝ≥0∞)⁻¹ ^ 2 + (2 : ℝ≥0∞)⁻¹ ^ 2 :=
        add_le_add (inv_two_pow_le_of_le (by norm_num)) (inv_two_pow_le_of_le (by norm_num))
    _ = (2 : ℝ≥0∞)⁻¹ := (inv_two_pow_add_self 1).trans (pow_one _)
    _ < 1 := ENNReal.inv_lt_one.2 ENNReal.one_lt_two

end LeanVM.RpmVcv

end
