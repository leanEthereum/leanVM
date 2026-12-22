/-
  LeanVM.Guest.CoreMode.Fn.pcs_queries.Fam

  `pcs_queries`' own residual families (`CoreMode/FnReg.lean`): in its loops, `0 < e(xi)` under a tie other than the
  first's (`tieFam`), and in its functions and loops the count's two bounds (`countFam`).
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_queries.FamDefs
public import LeanVM.Guest.CoreMode.Fn.pcs_queries.Data

namespace LeanVM.Guest.CoreMode.Own.pcs_queries

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.B1.Pcs

@[expose] public section

/-- **Its families**: `tieFam` or `countFam` at each loop, `countFam` at each specialisation, over the count and the
last query's word. -/
noncomputable def fams : List (FnId × (Fn → CRes → Bool)) :=
  rows.map (fun p ↦ (p.2.1, fun fn x ↦ tieFam fn x || countFam pqBound.idx pqNLast.idx x)) ++
    rows.map fun p ↦ (p.1, fun _ x ↦ countFam pqmN.idx pqmNLast.idx x)

end

end LeanVM.Guest.CoreMode.Own.pcs_queries
