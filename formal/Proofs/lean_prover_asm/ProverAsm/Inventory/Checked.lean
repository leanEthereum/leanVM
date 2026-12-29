module

public import ProverAsm.Inventory.Statement
public import ProverAsm.Inventory.Parsed.Functions
public import ProverAsm.Inventory.Parsed.Tables
import ProverAsm.Inventory.Forms
import ProverAsm.Inventory.Lists
import ProverAsm.Heavy
import ProverAsm.Inventory.Parsed.FunctionsEq
import ProverAsm.Inventory.Parsed.TablesEq

/-!
# The inventory of the x86-64 prover pin is what a second reader finds in the assembly

`inventory_checked`: `InventoryChecked` for the functions and the tables that `scripts/inventory-gen.py` reads from the
pinned assembly.
-/

namespace ProverAsm.Inventory

open NativeRustcX64 ProverAsm.Statement.X64

/-- The function at place `b` of the directory at place `a`. -/
private theorem mem_proverFunctions {f : String × Program} {dir : List (String × Program)} (a b : Nat)
    (ha : proverDirs[a]? = some dir) (hb : dir[b]? = some f) : f ∈ proverFunctions :=
  List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩

private theorem pinnedEntries : PinnedEntries :=
  ⟨mem_proverFunctions (dir := proveFns) 9 10 rfl rfl, mem_proverFunctions (dir := proveFns) 9 5 rfl rfl⟩

/-- **The inventory of the pinned prover is checked**: its functions and its read-only tables are those that a second
reader finds in the pinned assembly, and the symbolic executor is sound at each directive of them. -/
public theorem inventory_checked : InventoryChecked Parsed.parsed Parsed.tables :=
  ⟨pinnedEntries, Parsed.parsed_eq, Parsed.tables_eq, fun _ _ _ _ hd ↦ usedFormSound hd⟩

#guard_axioms inventory_checked

end ProverAsm.Inventory
