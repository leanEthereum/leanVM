/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_queries.Fam

  `lean_pcs_queries`' own residual families (`CoreMode/FnReg.lean`): in its loops, `0 < e(xi)` under a
  tie other than the first's (`tieFam`), in its functions and loops the count's bounds (`countFam`),
  and in its functions the last query's bound below the count's (`lastFam`).
-/

module

public import LeanVM.Guest.CoreMode.Fn.lean_pcs_queries.FamDefs
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_queries.Data

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_queries

open LeanVM.Guest LeanVM.Core LeanVM.Guest.B1.LeanPcs

@[expose] public section

/-- **Its families**: `tieFam` or `countFam` at each loop, `countFam` or `lastFam` at each
specialisation, over the count, the last query's word and the constant `g⁻¹` of the function's body.
-/
noncomputable def fams : List (FnId × (Fn → CRes → Bool)) :=
  rows.map (fun p ↦ (p.2.1, fun fn x ↦ tieFam fn x || countFam pqBound.idx pqNLast.idx x)) ++
    rows.map fun p ↦
        (p.1, fun _ x ↦ countFam pqmN.idx pqmNLast.idx x || lastFam pqmN.idx (pqmT + 7) x)

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_queries
