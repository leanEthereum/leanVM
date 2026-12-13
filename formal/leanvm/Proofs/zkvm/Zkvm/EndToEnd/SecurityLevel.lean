/-
  Zkvm.EndToEnd.SecurityLevel

  leanVM's knowledge-soundness bound at `2^120` and `2^123` permutation calls: the arithmetic of
  its security level.
-/

module

public import Spec.Zkvm.LeanVm
public import Security.LeanVm
public import Security.Snark
public import Theory.Zkvm.CompletenessChoice
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# leanVM's security level

`knowledgeSoundnessBound Q = (Q + 2^14)/2^125 + 5(Q + 2^14)²/2^256` grows with `Q` (`knowledgeSoundnessBound_mono`). Up to `2^120` calls it is at most `1/2^4` (`knowledgeSoundnessBound_le`), up to `2^123` below `1/2` (`knowledgeSoundnessBound_lt_half`): the security level `Zkvm.Statement.Theorems.leanVmSecurityLevel` reads off knowledge soundness. The constants are compared as rationals (`norm_num`).
-/

namespace LeanVM

@[expose] public section

/-- **The bound grows with the number of calls.** -/
theorem knowledgeSoundnessBound_mono {Q Q' : ℕ} (h : Q ≤ Q') :
    knowledgeSoundnessBound Q ≤ knowledgeSoundnessBound Q' := by
  have hq : (Q : ℚ) ≤ Q' := by exact_mod_cast h
  unfold knowledgeSoundnessBound
  gcongr

/-- **Up to `2^120` calls the bound is at most `1/2^4`.** -/
theorem knowledgeSoundnessBound_le {Q : ℕ} (h : Q ≤ 2 ^ 120) :
    knowledgeSoundnessBound Q ≤ 1 / 2 ^ 4 := by
  refine (knowledgeSoundnessBound_mono h).trans ?_
  unfold knowledgeSoundnessBound
  norm_num

/-- **Up to `2^123` calls the bound is below `1/2`.** -/
theorem knowledgeSoundnessBound_lt_half {Q : ℕ} (h : Q ≤ 2 ^ 123) :
    knowledgeSoundnessBound Q < 1 / 2 := by
  refine (knowledgeSoundnessBound_mono h).trans_lt ?_
  unfold knowledgeSoundnessBound
  norm_num

end
end LeanVM
