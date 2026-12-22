/-
  LeanVM.Guest.EndExecPcs

  `PcsStatementComplete`, what the guest's completeness takes of the leanPCS verifier's functions.
-/

module

public import LeanVM.Guest.EndExecGaps
public import LeanVM.Guest.B1.Pcs.Complete

/-!
# The leanPCS verifier's completeness, as the end theorems read it

`execGaps`, `guestExecution_complete_holds` (`EndExecFinal.lean`) and the end theorems above them
take `PcsStatementComplete`: `verify_lean_pcs_statement` complete on a raw statement's claims and
openings, at the deployed frame sizes and certificates. It is `B1.Pcs.pcsCompleteW`.
-/

namespace LeanVM.Guest.EndExec

public section

/-- **`verify_lean_pcs_statement` is complete on a raw statement.** -/
theorem pcsStatementComplete : PcsStatementComplete :=
  B1.Pcs.pcsCompleteW

end
end LeanVM.Guest.EndExec
