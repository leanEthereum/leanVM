/-
  LeanVM.Guest.Budget.PcsCap

  The size budget keeps a node's raw leanPCS openings within the guest's cap.
-/

module

public import LeanVM.Guest.Limits
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# The cap on a node's raw leanPCS openings

`main` refuses a node whose raw leanPCS statements hold more than `PCS_MAX_OPENINGS` claims
together. The size budget gives that cap: a raw opening weighs `rawPcsWeight`, so a node within
`nodeBudget` has at most `nodeBudget / rawPcsWeight` of them (`rawPcsOpenings_le_div`), which is at
most the guest's cap (`budget_div_rawPcsWeight`, the one place the weight's value is read).
-/

namespace LeanVM.Guest.Budget

open LeanVM.Node

@[expose] public section

/-- `PCS_MAX_OPENINGS`: the most claims of a node's raw leanPCS statements together. -/
abbrev pcsMaxOpenings : ℕ := guest_const% PCS_MAX_OPENINGS

variable {statement : NodeStatement} {witness : NodeWitness}

/-- **The raw leanPCS openings' weight is within the budget.** -/
theorem rawPcsWeight_mul_le (hlim : DeployedLimits statement witness) :
    rawPcsWeight * (witness.pcsStatements.map (·.2.length)).sum ≤ nodeBudget := by
  have h := hlim.withinBudget
  unfold nodeWeight at h
  omega

/-- **A node within the budget has at most `nodeBudget / rawPcsWeight` raw leanPCS openings.** -/
theorem rawPcsOpenings_le_div (hlim : DeployedLimits statement witness) :
    (witness.pcsStatements.map (·.2.length)).sum ≤ nodeBudget / rawPcsWeight :=
  (Nat.le_div_iff_mul_le rawPcsWeight_pos).mpr (by
    rw [Nat.mul_comm]; exact rawPcsWeight_mul_le hlim)

/-- **The budget admits at most the guest's cap of raw openings.** -/
theorem budget_div_rawPcsWeight : nodeBudget / rawPcsWeight ≤ pcsMaxOpenings := by decide

/-- **A node within the deployed limits has at most `PCS_MAX_OPENINGS` raw leanPCS openings**, the
claims of its raw statements together: what `main`'s range check of its chain's last cell asks. -/
theorem rawPcsOpenings_le_cap (hlim : DeployedLimits statement witness) :
    (witness.pcsStatements.map (·.2.length)).sum ≤ pcsMaxOpenings :=
  (rawPcsOpenings_le_div hlim).trans budget_div_rawPcsWeight

/-- A node within the deployed limits has at most `PCS_MAX_OPENINGS` raw leanPCS statements: each
holds a claim at least. -/
theorem rawPcsStatements_le_cap (hlim : DeployedLimits statement witness)
    (held : PcsStatementsHeld statement witness) :
    witness.pcsStatements.length ≤ pcsMaxOpenings :=
  held.length_le_openings.trans (rawPcsOpenings_le_cap hlim)

end
end LeanVM.Guest.Budget
