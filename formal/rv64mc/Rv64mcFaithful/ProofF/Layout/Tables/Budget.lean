/-
  Rv64mcFaithful.ProofF.Layout.Tables.Budget

  **`tables`' budget** (`WFcommon` rule 18; review `review-wl2-flushes.md`, finding 1): the parts' charges at the
  frozen peaks (`tablesCharges`, `Tables/Parts.lean`) sum to at most `tablesP`, the inequality `total_of_parts`
  takes. The charges are closed `Nat`s of the Model's values, so the kernel evaluates the sum (`decide +kernel`);
  `contract-fuzz/sim_tables_budget.py` computes the same sum from the code's allocations.

  ## Main definitions

  * `TablesBudget`, the obligation

  ## Main results

  * `tablesBudget`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.Parts

namespace Rv64mc.ProofF.Layout.Tables

open Rv64mc.ProofF.Shared.Contracts

/-- **`tables`' budget obligation**: the run's charge at the frozen peaks within `tablesP`. -/
def TablesBudget : Prop := total tablesCharges ≤ tablesP

set_option maxRecDepth 100000 in -- the kernel evaluates the 26 cells' charges
theorem tablesBudget : TablesBudget := by
  unfold TablesBudget; decide +kernel

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.tablesBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.tablesBudget
