/-
  LeanVM.Guest.B1.Pcs.Complete

  `verify_lean_pcs_statement`'s completeness, as `main` reads it, from its callees' placed lemmas.
-/

module

public import LeanVM.Guest.B1.Pcs.StatementNodePlaced
import LeanVM.Guest.B1.Pcs.OpenPlacedAll

/-!
# `verify_lean_pcs_statement`, completely

`pcsCompleteW` is `PcsCompleteW B2C.fs B2C.cert pcsHints pcsT pcsB`, the hypothesis of `main`'s
completeness on a raw leanPCS statement (`Budget/MainExact.lean`). It is `pcsCompleteW_of_callees`
at the placed lemmas of `pcs_claim` and `pcs_open`: the first is the hypothesis `PcsClaimPlaced`,
the second is `pcs_open_placedAll`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Guest

public section

/-- **`verify_lean_pcs_statement` is complete on the claims and openings of a statement**, each
opening accepted, at the deployed frame sizes and certificates: by a tree of the statement's
shape, popping its honest hints, exact at every node, within its shape's words. -/
theorem pcsCompleteW (hclaim : PcsClaimPlaced) :
    PcsCompleteW B2C.fs B2C.cert pcsHints pcsT pcsB :=
  pcsCompleteW_of_callees hclaim pcs_open_placedAll

end
end LeanVM.Guest.B1.Pcs
