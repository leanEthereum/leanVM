/-
  LeanVM.Guest.Budget.MainExact

  `MainExactHyp`: `main`'s families complete by trees exact at every node.
-/

module

public import LeanVM.Guest.Budget.ClosedPE
import LeanVM.Guest.B1.Pcs.Complete

/-!
# `main` exact

`mainExactHyp`: `MainExactHyp` from each child's `verify_sub` call exact (`vsExactHyp`) and `verify_lean_pcs_statement`'s completeness on a raw statement (`B1.Pcs.pcsCompleteW`), through `mainExactHyp_of_vs`.
-/

namespace LeanVM.Guest.Budget

@[expose] public section

/-- **`main`'s families still open, every node exact**: `MainExactHyp`. -/
theorem mainExactHyp : MainExactHyp :=
  mainExactHyp_of_vs B1.Pcs.pcsCompleteW vsExactHyp

end
end LeanVM.Guest.Budget
