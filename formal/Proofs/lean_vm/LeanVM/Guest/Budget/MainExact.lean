/-
  LeanVM.Guest.Budget.MainExact

  `MainExactHyp`: `main`'s families complete by trees exact at every node.
-/

module

public import LeanVM.Guest.Budget.ClosedPE
import LeanVM.Guest.B1.LeanPcs.Complete
import LeanVM.Guest.B1.LeanPcs.MergeStatement

/-!
# `main` exact

`mainExactHyp`: `MainExactHyp` from each child's `verify_sub` call exact (`vsExactHyp`) and
`verify_lean_pcs_statement`'s completeness on a raw statement (`B1.LeanPcs.leanPcsCompleteW`) and
`merge_lean_pcs_statements`' on a merge (`B1.LeanPcs.mergeCompleteW_of`), through `mainExactHyp_of_vs`.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Core

@[expose] public section

/-- **`main`'s families still open, every node exact**: `MainExactHyp`, at any cells the instance reads as placed (`DeployedRuns`). -/
theorem mainExactHyp {cert : FnId → V → ℕ} (hR : B1.VerifySub.DeployedRuns cert) : MainExactHyp cert :=
  mainExactHyp_of_vs (B1.LeanPcs.leanPcsCompleteW hR)
    (B1.LeanPcs.mergeCompleteW_of B1.LeanPcs.statementPlacedK_holds (by decide)) (vsExactHyp hR)

end
end LeanVM.Guest.Budget
