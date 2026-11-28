/-
  LeanVM.Guest.CoreData

  The core IR of the aggregation guest as data, its functions by index and by name, and their
  pairing with the compiled functions.
-/

module

public import LeanVM.Guest.Data.Core
public import LeanVM.Core.Find
public import LeanVM.Guest.Data.Names
public import LeanVM.Core.Renumber
public import LeanVM.Guest.Data.Functions
import all LeanVM.Guest.Data.Functions
public import LeanVM.Core.Code

/-!
# The guest's core IR

`coreProgram` is the elaborated guest's core IR (`Dsl.Program.core LeanVM.Guest.Program.program`) with every function renumbered (`Fn.renumber`: its values are `V.n 0`, `V.n 1`, ..., the parameters first), written out by `lake exe guest-core` (one definition `Fn.<key>.core` per function keyed by its stable name, in its pack `Pack/P<k>/Core.lean` or, when long, its own `Pack/<key>/Core.lean`, listed in the compiler's order by `Data/Core.lean`, which keeps `Data.core{j}` as an abbreviation of function `j`), so that no proof evaluates the elaboration; `lake exe guest-core --values f` prints the elaboration's name of each value of `f`. `tests/LeanVMTests/Guest/CoreDataCheck.lean` reads the definitions back and compares them with the renumbered elaboration. Renumbering changes no relation (`Program.rel_map_renumber`). The data is noncomputable: it is a term for the kernel and the proofs, never compiled.

* `coreProgram[j]? = some Data.core{j}` is `rfl` (under a `maxRecDepth` above the default for a
  large `j`), unfolding the function list only;
* `coreProgram.find? name = some f` is `Program.find?_of_indexOf?` (`CoreFind.lean`), from
  `coreProgram[j]? = some f` and `coreProgram.indexOf? name = some j`; deciding the latter compares
  `name` with the names before it in the kernel, slowly, so the proofs use `coreProgram_find?_at`
  (`B1/Common/Find.lean`) instead, from `coreProgram[j]? = some f` and the names' distinctness
  (`CoreNames.lean`);
* `name_eq_compiled`: function `j` has the name of compiled function `j + 1` of
  `Data.functions`, after `__jump_tables`;
* by compiled index: `fnOf j` is compiled function `j` (`Data.functions`, `__jump_tables` at `0`,
  `main` at `1`, `nFns` of them) and `coreOf j` its core IR function (`coreProgram`, which starts
  at `main`).
-/

namespace LeanVM.Guest

open Core

@[expose] public section

/-- The guest's core IR, `main` first. -/
noncomputable def coreProgram : Program := Data.coreFunctions

theorem coreProgram_length : coreProgram.length = core_count% := by decide +kernel

/-- Function `j` has the name of compiled function `j + 1`, after `__jump_tables`. -/
theorem names_eq : coreProgram.map Fn.name = Data.functions.tail.map CompiledFunction.name := by
  decide +kernel

theorem name_eq_compiled {j : Nat} {f : Fn} {c : CompiledFunction} (hf : coreProgram[j]? = some f)
    (hc : Data.functions[j + 1]? = some c) : f.name = c.name := by
  have h := congrArg (·[j]?) names_eq
  simp only [List.getElem?_map, hf, List.getElem?_tail, hc, Option.map_some] at h
  exact Option.some.inj h

/-- The number of compiled functions. -/
def nFns : ℕ := fn_count%

instance : Inhabited CompiledFunction := ⟨⟨"", 0, 0, []⟩⟩

/-- Compiled function `j`. -/
def fnOf (j : ℕ) : CompiledFunction := listElementOrDefault Data.functions j default

/-- The core IR function of compiled function `j ≥ 1`. -/
noncomputable def coreOf (j : ℕ) : Core.Fn := listElementOrDefault coreProgram (j - 1) default

end
end LeanVM.Guest
