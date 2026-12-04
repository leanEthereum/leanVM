/-
  Zkvm.EndToEnd.SecurityLevel

  leanVM's knowledge-soundness bound at `2^120` and `2^123` permutation calls: the arithmetic of
  its security level.
-/

module

public import Zkvm.Statement.LeanVmSpec
public import Zkvm.Statement.LeanVm
public import Zkvm.Statement.CostMachine
public import Zkvm.Statement.CompletenessChoice
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# leanVM's security level

`knowledgeSoundnessBound Q = (Q + 2^14)·2^-125 + 5(Q + 2^14)²·2^-256` grows with `Q` (`knowledgeSoundnessBound_mono`). Up to `2^120` calls it is at most `2^-4` (`knowledgeSoundnessBound_le`), up to `2^123` below `1/2` (`knowledgeSoundnessBound_lt_half`): the security level `Zkvm.Statement.Theorems.leanVmSecurityLevel` reads off knowledge soundness. The constants are compared as real numbers (`knowledgeSoundnessBound_eq_coe`, then `norm_num`).
-/

namespace LeanVM

open scoped ENNReal NNReal

@[expose] public section

/-- The bound is that of a nonnegative real. -/
theorem knowledgeSoundnessBound_eq_coe (Q : ℕ) :
    knowledgeSoundnessBound Q = (((Q + 2 ^ 14 : ℝ≥0) * 2⁻¹ ^ 125 +
      5 * (Q + 2 ^ 14 : ℝ≥0) ^ 2 * 2⁻¹ ^ 256 : ℝ≥0) : ℝ≥0∞) := by
  rw [knowledgeSoundnessBound]
  push_cast [ENNReal.coe_inv_two]
  rfl

/-- **The bound grows with the number of calls.** -/
theorem knowledgeSoundnessBound_mono {Q Q' : ℕ} (h : Q ≤ Q') :
    knowledgeSoundnessBound Q ≤ knowledgeSoundnessBound Q' := by
  unfold knowledgeSoundnessBound
  gcongr

/-- **Up to `2^120` calls the bound is at most `2^-4`.** -/
theorem knowledgeSoundnessBound_le {Q : ℕ} (h : Q ≤ 2 ^ 120) :
    knowledgeSoundnessBound Q ≤ (2 : ℝ≥0∞)⁻¹ ^ 4 := by
  refine (knowledgeSoundnessBound_mono h).trans ?_
  rw [knowledgeSoundnessBound_eq_coe, show (2 : ℝ≥0∞)⁻¹ ^ 4 = ((2⁻¹ ^ 4 : ℝ≥0) : ℝ≥0∞) by
    push_cast [ENNReal.coe_inv_two]; rfl, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  norm_num

/-- **Up to `2^123` calls the bound is below `1/2`.** -/
theorem knowledgeSoundnessBound_lt_half {Q : ℕ} (h : Q ≤ 2 ^ 123) :
    knowledgeSoundnessBound Q < (2 : ℝ≥0∞)⁻¹ := by
  refine (knowledgeSoundnessBound_mono h).trans_lt ?_
  rw [knowledgeSoundnessBound_eq_coe, ← ENNReal.coe_inv_two, ENNReal.coe_lt_coe,
    ← NNReal.coe_lt_coe]
  push_cast
  norm_num

end
end LeanVM
