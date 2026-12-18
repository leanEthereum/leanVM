/-
  LeanVM.Guest.Budget.MainExact

  `MainExactHyp`, proved: `main`'s families complete by trees exact at every node, with no hypothesis left.
-/

module

public import LeanVM.Guest.Budget.ClosedPE

/-!
# `main` exact

`mainExactHyp`: `MainExactHyp` from each child's `verify_sub` call exact (`vsExactHyp`) through `mainExactHyp_of_vs`.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Core

@[expose] public section

/-- **`main`'s families still open, every node exact**: `MainExactHyp`, at any cells the instance reads as placed (`DeployedRuns`). -/
theorem mainExactHyp {cert : FnId → V → ℕ} (hR : B1.VerifySub.DeployedRuns cert) : MainExactHyp cert :=
  mainExactHyp_of_vs (vsExactHyp hR)

end
end LeanVM.Guest.Budget
