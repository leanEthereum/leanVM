/-
  LeanVM.Guest.CoreMode.Fn.level_queries.Data

  `level_queries`' own routing data (`CoreMode/FnReg.lean`): its specializations' semantic contracts' obligations,
  proved by hand (`CoreMode.semB`): no contract of their own, their callees `opening_queries` and `level_repeats` with
  theirs.
-/

module

public import LeanVM.Guest.B1.Whir.HelperTables
public import LeanVM.Guest.CoreMode.Defs

namespace LeanVM.Guest.CoreMode.Own.level_queries

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **Their obligations are proved by hand** (`CoreMode.semB`), no run exempt: a row of `lqTable` each. -/
def semFns : List (FnId × (CRun → Bool) × (CRun → Bool)) :=
  B1.Whir.lqTable.map fun e ↦ (e.1, (fun _ ↦ false), fun _ ↦ false)

end

end LeanVM.Guest.CoreMode.Own.level_queries
