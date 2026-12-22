/-
  LeanVM.Guest.B1.Pcs.Complete

  `verify_lean_pcs_statement`'s completeness, as `main` reads it, from its callees' placed lemmas.
-/

module

public import LeanVM.Guest.B1.Pcs.StatementNodePlaced
public import LeanVM.Guest.B1.Pcs.StatementPlaced

/-!
# `verify_lean_pcs_statement`, completely

`pcsCompleteW` is `PcsCompleteW B2C.fs B2C.cert pcsHints pcsT pcsB`, the hypothesis of `main`'s
completeness on a raw leanPCS statement (`Budget/MainExact.lean`). It is assembled from the placed
lemmas of the functions `verify_lean_pcs_statement` and `pcs_claim_opening` call:

* `pcs_statement` (`pcs_statement_placed`, `pcsStatementPlaced`);
* `pcs_claim` and `pcs_open`, taken as the hypotheses `PcsClaimPlaced` and `PcsOpenPlaced`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Guest

public section

/-- `pcs_statement`'s placed lemma, in the form `verify_lean_pcs_statement`'s takes. -/
theorem pcsStatementPlaced : PcsStatementPlaced :=
  fun _ h1 h16 h40 hlE slotE Lin hhl hslot ↦ pcs_statement_placed h1 h16 h40 hlE slotE Lin hhl hslot

/-- **`verify_lean_pcs_statement` is complete on the claims and openings of a statement**, each
opening accepted, at the deployed frame sizes and certificates: by a tree of the statement's
shape, popping its honest hints, exact at every node, within its shape's words. -/
theorem pcsCompleteW (hclaim : PcsClaimPlaced) (hopen : PcsOpenPlaced) :
    PcsCompleteW B2C.fs B2C.cert pcsHints pcsT pcsB :=
  pcsCompleteW_of_callees hclaim hopen pcsStatementPlaced

end
end LeanVM.Guest.B1.Pcs
