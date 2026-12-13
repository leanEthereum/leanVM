/-
  Guest.CoreMode.Fn.opening_first.Fam

  `opening_first`'s own residual family (`CoreMode/FnReg.lean`): a path window read through the run of the path before
  (`Own.opening_queries.winFam`).
-/

module

public import Guest.CoreMode.Fn.opening_queries.FamDefs
public import Guest.CoreMode.Fn.opening_first.Data
public import Guest.Functions.Opening.QueriesLoops

namespace LeanVM.Guest.CoreMode.Own.opening_first

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Functions
open LeanVM.Guest.CoreMode.Own.opening_queries (winFam prevOf)

@[expose] public section

/-- **Its family**: `winFam` at each specialization, a level-0 shape's, over its queries and last query, the linked
path's run its first ghost word. -/
noncomputable def fams : List (FnId × (Fn → CRes → Bool)) :=
  (openingQueriesLoops.filter fun p ↦ p.2.2.2.base == 1).map fun p ↦
    (p.2.2.1, winFam p.2.2.2.pd oqFQueries oqFNLast (prevOf vgLoops p.2.2.1))

end

end LeanVM.Guest.CoreMode.Own.opening_first
