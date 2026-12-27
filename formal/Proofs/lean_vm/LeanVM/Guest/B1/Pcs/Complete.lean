/-
  LeanVM.Guest.B1.Pcs.Complete

  `verify_lean_pcs_statement`'s completeness, as `main` reads it, from its callees' placed lemmas.
-/

module

public import LeanVM.Guest.B1.Pcs.StatementNodePlaced
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
import LeanVM.Guest.B1.Pcs.OpenPlacedAll
import LeanVM.Guest.B1.Pcs.ClaimPlaced

/-!
# `verify_lean_pcs_statement`, completely

`pcsCompleteW` is `PcsCompleteW Deployed.fs cert Prover.pcsStatementHints pcsT pcsB`, at any cells `cert` the instance reads as placed (`DeployedRuns`), the hypothesis of `main`'s completeness on a raw leanPCS statement (`Budget/MainExact.lean`). It is `pcsCompleteW_of_callees` at the placed lemmas of `pcs_claim` and `pcs_open`, `pcsClaimPlaced` and `pcs_open_placedAll`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Guest LeanVM.Core

public section

variable {cert : FnId → V → ℕ}

/-- **`verify_lean_pcs_statement` is complete on the claims and opening proofs of a statement**, each opening proof accepted, at the deployed frame sizes: by a tree of the statement's shape, popping its honest hints, exact at every node, within its shape's words. -/
theorem pcsCompleteW (hR : B1.VerifySub.DeployedRuns cert) :
    PcsCompleteW Deployed.fs cert Prover.pcsStatementHints pcsT pcsB :=
  pcsCompleteW_of_callees pcsClaimPlaced (pcs_open_placedAll hR)

end
end LeanVM.Guest.B1.Pcs
