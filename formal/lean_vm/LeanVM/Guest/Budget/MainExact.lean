/-
  LeanVM.Guest.Budget.MainExact

  `MainExactHyp`, proved: `main`'s families complete by trees exact at every node, with no hypothesis left.
-/

module

public import LeanVM.Guest.Budget.ClosedPE
import LeanVM.Guest.B1.Whir.CRecHosFs

/-!
# `main` exact

`mainExactHyp`: `MainExactHyp` from `verify_sub`'s callees exact at the deployed frame sizes (`vs_kids_exact_fs`)
through `mainExactHypL5_of_kids` and `mainExactHyp_of_l5`.
-/

namespace LeanVM.Guest.Budget

@[expose] public section

/-- **The children's loop, every node exact.** -/
theorem mainExactHypL5 : MainExactHypL5 :=
  mainExactHypL5_of_kids B1.VerifySub.vs_kids_exact_fs

/-- **`main`'s families still open, every node exact**: `MainExactHyp`, with no hypothesis. -/
theorem mainExactHyp : MainExactHyp := mainExactHyp_of_l5 mainExactHypL5

end
end LeanVM.Guest.Budget
