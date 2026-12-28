/-
  LeanVM.Guest.B1.LeanPcs.MergeStatement

  What `merge_lean_pcs_statements`' proofs take of `lean_pcs_statement`, discharged.
-/

module

public import LeanVM.Guest.B1.LeanPcs.MergePlaced
public import LeanVM.Guest.B1.LeanPcs.StatementPlaced

/-!
# `lean_pcs_statement` for the merge

The merge's soundness takes `lean_pcs_statement`'s role on every memory image
(`lean_pcs_statement_sound`), and its completeness takes `StatementPlacedK` at the shape
`stmtHashShp` (`lean_pcs_statement_placed`).
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Budget

@[expose] public section

/-- **`lean_pcs_statement` is placed at every count of claims**, at the shape `stmtHashShp`. -/
theorem statementPlacedK_holds {cert : FnId → V → ℕ} : StatementPlacedK cert stmtHashShp :=
  fun _ ↦ lean_pcs_statement_placed

/-- **`merge_lean_pcs_statements` is sound**: a run writes the merged statement of the hashes its
frame holds (`mergeHashesOf`). -/
theorem mergeSoundW : MergeSoundW mergeHashesOf :=
  mergeSoundW_of fun _ ↦ lean_pcs_statement_sound

end
end LeanVM.Guest.B1.LeanPcs
