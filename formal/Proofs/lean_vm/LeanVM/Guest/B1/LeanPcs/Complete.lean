/-
  LeanVM.Guest.B1.LeanPcs.Complete

  `verify_lean_pcs_statement`'s completeness, as `main` reads it, from its callees' placed lemmas.
-/

module

public import LeanVM.Guest.B1.LeanPcs.StatementNodePlaced
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
import LeanVM.Guest.B1.LeanPcs.OpenPlacedAll
import LeanVM.Guest.B1.LeanPcs.ClaimPlaced

/-!
# `verify_lean_pcs_statement`, completely

`leanPcsCompleteW` is `LeanPcsCompleteW Deployed.fs cert Prover.leanPcsStatementHints leanPcsT leanPcsB`, at any cells `cert` the instance reads as placed (`DeployedRuns`), the hypothesis of `main`'s completeness on a raw leanPCS statement (`Budget/MainExact.lean`). It is `leanPcsCompleteW_of_callees` at the placed lemmas of `lean_pcs_claim` and `lean_pcs_open`, `leanPcsClaimPlaced` and `lean_pcs_open_placedAll`.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Guest LeanVM.Core

public section

variable {cert : FnId → V → ℕ}

/-- **`verify_lean_pcs_statement` is complete on the claims and opening proofs of a statement**, each opening proof accepted, at the deployed frame sizes: by a tree of the statement's shape, popping its honest hints, exact at every node, within its shape's words. -/
theorem leanPcsCompleteW (hR : B1.VerifySub.DeployedRuns cert) :
    LeanPcsCompleteW Deployed.fs cert Prover.leanPcsStatementHints leanPcsT leanPcsB :=
  leanPcsCompleteW_of_callees leanPcsClaimPlaced (lean_pcs_open_placedAll hR)

end
end LeanVM.Guest.B1.LeanPcs
