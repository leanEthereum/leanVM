/-
  LeanVM.Protocol.ErrorBounds

  The errors of `LeanVM.Protocol.Errors` bounded in bits: the arithmetic of the end statements.
-/

module

public import LeanVM.Protocol.Errors
import Common.Linear

/-!
# The errors in bits

`LeanVM.Protocol.Errors` defines the errors the proofs establish; the end statements bound them
in bits (knowledge soundness's in `LeanVM.Protocol.LeanVMSoundAS`, `soundnessRpmAS_le_statement`).
-/

namespace LeanVM

open scoped ENNReal

@[expose] public section

theorem verifierQueries_eq : verifierQueries = 13708 := rfl

theorem rpmError_eq (q : ℕ) :
    rpmError q = ((q ^ 2 : ℕ) : ℝ≥0∞) / ((2 ^ 508 : ℕ) : ℝ≥0∞) := by
  rw [rpmError, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]

theorem verifierPermCalls_eq : verifierPermCalls = 13708 * 2 ^ 30 := rfl

end

end LeanVM
