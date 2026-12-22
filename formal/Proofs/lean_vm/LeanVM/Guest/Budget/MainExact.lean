/-
  LeanVM.Guest.Budget.MainExact

  `MainExactHyp`, from `verify_lean_pcs_statement`'s completeness on a raw statement: `main`'s families complete by
  trees exact at every node.
-/

module

public import LeanVM.Guest.Budget.ClosedPE

/-!
# `main` exact

`mainExactHyp`: `MainExactHyp` from each child's `verify_sub` call exact (`vsExactHyp`) through `mainExactHyp_of_vs`, given `verify_lean_pcs_statement`'s completeness at the deployed instance.
-/

namespace LeanVM.Guest.Budget

@[expose] public section

/-- **`main`'s families still open, every node exact**: `MainExactHyp`, given `verify_lean_pcs_statement` complete on
a raw statement's claims and openings at the deployed instance. -/
theorem mainExactHyp
    (hpcsC : B1.Pcs.PcsCompleteW B2C.fs B2C.cert B1.Pcs.pcsHints B1.Pcs.pcsT B1.Pcs.pcsB) : MainExactHyp :=
  mainExactHyp_of_vs hpcsC vsExactHyp

end
end LeanVM.Guest.Budget
