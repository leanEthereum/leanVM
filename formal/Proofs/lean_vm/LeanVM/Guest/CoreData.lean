/-
  LeanVM.Guest.CoreData

  The core IR of the aggregation guest as data, its functions numbered as the compiled functions.
-/

module

public import LeanVM.Guest.Data.Core
public import LeanVM.Guest.Data.Names
public import LeanVM.Guest.Data.Functions
import all LeanVM.Guest.Data.Functions

/-!
# The guest's core IR

`coreProgram` is the DSL guest elaborated (`Dsl.Program.assemble LeanVM.Guest.Program.program`) with every function renumbered
(`Fn.renumber`: its values are `V.n 0`, `V.n 1`, ..., the parameters first), written out by
`lake exe guest-core` (one definition `Fn.<key>.core` per function keyed by its stable name, in
its pack `Pack/P<k>/Core.lean` or, when long, its own `Pack/<key>/Core.lean`, listed in the
compiler's order by `Data/Core.lean`, which keeps `Data.core{j}` as an abbreviation of function
`j`), so that no proof evaluates the elaboration; `lake exe guest-core --values f` prints the
elaboration's name of each value of `f`.
`tests/LeanVMTests/Guest/CoreDataCheck.lean` reads the definitions back and compares them with the
renumbered DSL elaboration. The data is
noncomputable: it is a term for the kernel and the proofs, never compiled.

* `coreProgram[j]? = some Data.core{j}` is `rfl` (under a `maxRecDepth` above the default for a
  large `j`), unfolding the function list only;
* `coreProgram_ids`: function `j` has the index `j + 1` (`Fn.id`), its compiled function's, after
  `__jump_tables`, so `coreProgram.find? (j + 1) = some f` (`CoreIds.lean`);
* by compiled index: `fnOf j` is compiled function `j` (`Data.functions`, `__jump_tables` at `0`,
  `main` at `1`, `nFns` of them) and `coreOf j` its core IR function (`coreProgram`, which starts
  at `main`).
-/

namespace LeanVM.Guest

open LeanVM.Core Core

@[expose] public section

/-- The guest's core IR, `main` first. -/
noncomputable def coreProgram : Program := Data.coreFunctions

theorem coreProgram_length : coreProgram.length = core_count% := by decide +kernel

/-- **Function `j` (from `0`) has the index `j + 1`** (`Fn.id`, `FnId`): its compiled function's, after
`__jump_tables`. -/
theorem coreProgram_ids : coreProgram.map Fn.id = List.range' 1 core_count% := by decide +kernel

/-- The number of compiled functions. -/
def nFns : ℕ := fn_count%

instance : Inhabited CompiledFunction := ⟨⟨"", 0, 0, []⟩⟩

/-- Compiled function `j`. -/
noncomputable def fnOf (j : ℕ) : CompiledFunction := listElementOrDefault Data.functions j default

/-- The core IR function of compiled function `j ≥ 1`. -/
noncomputable def coreOf (j : ℕ) : Core.Fn := listElementOrDefault coreProgram (j - 1) default

end
end LeanVM.Guest
