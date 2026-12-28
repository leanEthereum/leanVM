/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_path.Fam

  `lean_pcs_path`'s own residual family (`CoreMode/FnReg.lean`): a window read through a record's windows
  pointer, a merged path's hinted owner before the path, and the arm of its part's dispatch
  (`pathFam`).
-/

module

public import LeanVM.Guest.CoreMode.Fn.lean_pcs_path.FamDefs
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_path.Data

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_path

open LeanVM.Guest LeanVM.Core

@[expose] public section

/-- **Its family**: `pathFam` at each specialisation, at its tie and its window count. -/
noncomputable def fams : List (FnId × (Fn → CRes → Bool)) :=
    rows.map fun p ↦ (p.1, pathFam p.2.1 p.2.2)

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_path
