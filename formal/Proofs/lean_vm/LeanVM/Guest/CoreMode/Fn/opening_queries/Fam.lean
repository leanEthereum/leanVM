/-
  LeanVM.Guest.CoreMode.Fn.opening_queries.Fam

  `opening_queries`' own residual families (`CoreMode/FnReg.lean`): in its loops, a path window read through the run of
  the path before (`winFam`); in a level-0 specialization, the parity `odd_g` in each branch of its test (`oddFam`).
-/

module

public import LeanVM.Guest.CoreMode.Fn.opening_queries.FamDefs
public import LeanVM.Guest.CoreMode.Fn.opening_queries.Data
public import LeanVM.Guest.B1.Opening.QueriesLoops

namespace LeanVM.Guest.CoreMode.Own.opening_queries

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.B1

@[expose] public section

/-- **Its families**: `winFam` at each loop, over its queries and last query, the linked path's run its first ghost
word; `oddFam` at each level-0 specialization. -/
noncomputable def fams : List (FnId × (Fn → CRes → Bool)) :=
  (openingQueriesLoops.map fun p ↦ (p.2.1, winFam p.2.2.2.pd oqQueries oqNLast (prevOf vgLoops p.2.1))) ++
    ((openingQueriesLoops.filter fun p ↦ p.2.2.2.base == 1).map fun p ↦ (p.1, oddFam oqMOdd))

end

end LeanVM.Guest.CoreMode.Own.opening_queries
