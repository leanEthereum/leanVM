/-
  LeanVM.Protocol.ErrorBounds

  The errors of `LeanVM.Protocol.Errors` bounded in bits: the arithmetic of the end statements.
-/

module

public import LeanVM.Protocol.Errors

/-!
# The errors in bits

`LeanVM.Protocol.Errors` defines the errors the proofs establish; the end statements bound them
in bits (knowledge soundness's in `LeanVM.Protocol.LeanVMSoundAS`, `soundnessRpmAS_le_statement`).
-/

namespace LeanVM

open scoped ENNReal

@[expose] public section

theorem verifierQueries_eq : verifierQueries = 12767 := rfl

theorem verifierPermCalls_eq : verifierPermCalls = 12767 * 2 ^ 30 := rfl

end

end LeanVM
