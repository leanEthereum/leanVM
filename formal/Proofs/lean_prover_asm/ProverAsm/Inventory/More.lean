module

public import ProverAsm.Inventory.Statement
public import ProverAsm.Inventory.Parsed.FunctionsMore
public import Bridge.ProverAsm.StatementX64.FunctionsMore
import ProverAsm.Inventory.Forms
import ProverAsm.Heavy
import ProverAsm.Inventory.Parsed.FunctionsMoreEq

/-!
# The second list of the prover pin's functions is what a second reader finds in the assembly

`inventory_more_checked`: for `proverFunctionsMore`, what `inventory_checked` says of the functions of
`proverFunctions`. It adds nothing to `InventoryChecked`, which is about the first list alone.
-/

namespace ProverAsm.Inventory

open NativeRustcX64 ProverAsm.Statement.X64

/-- **The second list of the pinned prover's functions is checked**: they are those that a second reader finds in the
pinned assembly, in the same order, and the symbolic executor is sound at each directive of them. -/
public theorem inventory_more_checked : proverFunctionsMore = Parsed.parsedMore ∧
    ∀ f ∈ proverFunctionsMore, ∀ j d, f.2[j]? = some d → UsedFormSound f.2 j d :=
  ⟨Parsed.parsedMore_eq, fun _ _ _ _ hd ↦ usedFormSound hd⟩

#guard_axioms inventory_more_checked

end ProverAsm.Inventory
