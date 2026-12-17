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

/-- **`main`'s families still open, every node exact**: `MainExactHyp`, with no hypothesis. -/
theorem mainExactHyp : MainExactHyp := mainExactHyp_of_vs vsExactHyp

end
end LeanVM.Guest.Budget
