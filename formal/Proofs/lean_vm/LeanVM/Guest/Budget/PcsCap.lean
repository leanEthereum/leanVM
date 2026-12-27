/-
  LeanVM.Guest.Budget.PcsCap

  The size budget keeps a node's raw leanPCS opening proofs within the guest's cap.
-/

module

public import LeanVM.Guest.Limits
public import LeanVM.Guest.B1.Main.Interface

/-!
# The cap on a node's raw leanPCS opening proofs

`main` refuses a node whose raw leanPCS statements hold more than `PCS_MAX_OPENINGS` claims
together. The size budget gives that cap: a raw opening proof weighs `rawPcsWeight`, so a node
within `nodeBudget` has at most `nodeBudget / rawPcsWeight` of them (`rawPcsOpenings_le_div`), which
is at most the guest's cap (`budget_div_rawPcsWeight`; `Fits.lean`'s `words_le` and `instrs_le` read
the weight's value too).
-/

namespace LeanVM.Guest.Budget

open LeanVM.Node
open LeanVM.Guest.B1.Main (pcsMaxOpenings)

@[expose] public section

variable {statement : NodeStatement} {witness : NodeWitness}

/-- **The raw leanPCS opening proofs' weight is within the budget.** -/
theorem rawPcsWeight_mul_le (hlim : DeployedLimits statement witness) :
    rawPcsWeight * (witness.pcsStatements.map (·.2.length)).sum ≤ nodeBudget := by
  have h := hlim.withinBudget
  unfold nodeWeight at h
  omega

/-- **A node within the budget has at most `nodeBudget / rawPcsWeight` raw leanPCS opening
proofs.** -/
theorem rawPcsOpenings_le_div (hlim : DeployedLimits statement witness) :
    (witness.pcsStatements.map (·.2.length)).sum ≤ nodeBudget / rawPcsWeight :=
  (Nat.le_div_iff_mul_le rawPcsWeight_pos).mpr (by
    rw [Nat.mul_comm]; exact rawPcsWeight_mul_le hlim)

/-- **The budget admits at most the guest's cap of raw opening proofs.** -/
theorem budget_div_rawPcsWeight : nodeBudget / rawPcsWeight ≤ pcsMaxOpenings := by decide

/-- **A node within the deployed limits has at most `PCS_MAX_OPENINGS` raw leanPCS opening proofs**,
the claims of its raw statements together: what `main`'s range check of its chain's last cell
asks. -/
theorem rawPcsOpenings_le_cap (hlim : DeployedLimits statement witness) :
    (witness.pcsStatements.map (·.2.length)).sum ≤ pcsMaxOpenings :=
  (rawPcsOpenings_le_div hlim).trans budget_div_rawPcsWeight

end
end LeanVM.Guest.Budget
