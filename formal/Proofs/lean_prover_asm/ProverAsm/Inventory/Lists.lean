module

public import Bridge.ProverAsm.StatementX64.Tables
import ProverAsm.Heavy

/-!
# The inventory's longer lists hold the contracts' lists

`Bus.tablesRodataAll` and `Commit.X64.commitTablesAll` hold each table of `Bus.tablesRodata` and
`Commit.X64.commitTables`.
-/

namespace ProverAsm.Inventory

open ProverAsm.Statement

public section

/-- Each table that the contract of `verifier::layout::tables` states is in the inventory's list. -/
theorem tablesRodata_subset : Bus.tablesRodata ⊆ Bus.tablesRodataAll := List.subset_append_left _ _

/-- Each table that the contract of the commitment states is in the inventory's list. -/
theorem commitTables_subset : Commit.X64.commitTables ⊆ Commit.X64.commitTablesAll := List.subset_append_left _ _

end

#guard_axioms tablesRodata_subset
#guard_axioms commitTables_subset

end ProverAsm.Inventory
