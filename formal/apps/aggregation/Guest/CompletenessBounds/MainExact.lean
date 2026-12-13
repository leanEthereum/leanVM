/-
  Guest.CompletenessBounds.MainExact

  `MainExactHyp`, proved: `main`'s families complete by trees exact at every node, with no hypothesis left.
-/

module

public import Guest.CompletenessBounds.ClosedPE

/-!
# `main` exact

`mainExactHyp`: `MainExactHyp` from the children's loop exact (`mainExactHypL5`) through `mainExactHyp_of_l5`.
-/

namespace LeanVM.Guest.Budget

@[expose] public section

/-- **`main`'s families still open, every node exact**: `MainExactHyp`, with no hypothesis. -/
theorem mainExactHyp : MainExactHyp := mainExactHyp_of_l5 mainExactHypL5

end
end LeanVM.Guest.Budget
