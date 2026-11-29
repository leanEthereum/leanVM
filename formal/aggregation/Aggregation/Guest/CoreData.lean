/-
  Aggregation.Guest.CoreData

  The core IR of the aggregation guest as data, its functions numbered as the compiled functions.
-/

module

public import Aggregation.Guest.Data.Core
public import Aggregation.Guest.CoreFind
public import Aggregation.Guest.Data.Names
public import Aggregation.Guest.Renumber
public import Aggregation.Guest.Data.Functions
import all Aggregation.Guest.Data.Functions
public import Aggregation.Guest.Code

/-!
# The guest's core IR

`coreProgram` is `Expand.expandProgram Data.guest` with every function renumbered
(`Fn.renumber`: its values are `V.n 0`, `V.n 1`, ..., the parameters first), written out by
`lake exe guest-core` (one definition `Fn.<key>.core` per function keyed by its stable name, in
its pack `Pack/P<k>/Core.lean` or, when long, its own `Pack/<key>/Core.lean`, listed in the
compiler's order by `Data/Core.lean`, which keeps `Data.core{j}` as an abbreviation of function
`j`), so that no proof evaluates the expansion; `lake exe guest-core --values f` prints the
expansion's name of each value of `f`.
`tests/AggregationTests/Guest/CoreDataCheck.lean` reads the definitions back and compares them with the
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

theorem coreProgram_length : coreProgram.length = core_count% := by decide +kernel

/-- **Function `j` (from `0`) has the index `j + 1`** (`Fn.id`, `FnId`): its compiled function's, after
`__jump_tables`. -/
theorem coreProgram_ids : coreProgram.map Fn.id = List.range' 1 core_count% := by decide +kernel

end
end LeanVM.Guest
