/-
  LeanVM.Guest.CoreData

  The core IR of the aggregation guest as data, its functions numbered as the compiled functions.
-/

module

public import LeanVM.Guest.Data.Core
public import LeanVM.Guest.Data.Names
import all LeanVM.Guest.Data.Functions
public meta import LeanVM.Guest.KernelLit

/-!
# The guest's core IR

`coreProgram` is `Expand.expandProgram Data.guest` with every function renumbered
(`Fn.renumber`: its values are `V.n 0`, `V.n 1`, ..., the parameters first), written out by
`lake exe guest-core` (one definition `Fn.<key>.core` per function keyed by its stable name, in
its pack `Pack/P<k>/Core.lean` or, when long, its own `Pack/<key>/Core.lean`, listed in the
compiler's order by `Data/Core.lean`, which keeps `Data.core{j}` as an abbreviation of function
`j`), so that no proof evaluates the expansion; `lake exe guest-core --values f` prints the
expansion's name of each value of `f`.
`tests/LeanVMTests/Guest/CoreDataCheck.lean` reads the definitions back and compares them with the
renumbered expansion. The data is
noncomputable: it is a term for the kernel and the proofs, never compiled.

* `coreProgram[j]? = some Data.core{j}` is `rfl` (under a `maxRecDepth` above the default for a
  large `j`), unfolding the function list only;
* `coreProgram_ids`: function `j` has the index `j + 1` (`Fn.id`), its compiled function's, after
  `__jump_tables`, so `coreProgram.find? (j + 1) = some f` (`CoreIds.lean`).
-/

namespace LeanVM.Guest

open Core

@[expose] public section

/-- The guest's core IR, `main` first. -/
noncomputable def coreProgram : Program := Data.coreFunctions

open Lean Elab Term Meta in
elab "coreIdsVal%" : term => do
  let e ← elabTerm (← `(coreProgram.map Fn.id)) none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  liftM ((KernelLit.nf e).run' {})

-- Compile the IDs, not the noncomputable function bodies.
set_option maxRecDepth 8192 in
private def nativeCoreIds : List Nat := coreIdsVal%

set_option maxRecDepth 8192 in
private kernel_rfl nativeCoreIds_eq : coreProgram.map Fn.id = nativeCoreIds

theorem coreProgram_length : coreProgram.length = core_count% := by
  rw [← List.length_map (f := Fn.id), nativeCoreIds_eq]
  native_decide

/-- **Function `j` (from `0`) has the index `j + 1`** (`Fn.id`, `FnId`): its compiled function's, after
`__jump_tables`. -/
theorem coreProgram_ids : coreProgram.map Fn.id = List.range' 1 core_count% := by
  rw [nativeCoreIds_eq]
  native_decide

end
end LeanVM.Guest
