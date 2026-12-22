/-
  LeanVM.Guest.CoreMode.Fn.pcs_shape.Fam

  The residual families of the functions that read the leanPCS shape record (`CoreMode/FnReg.lean`): the rows
  families.
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_shape.RowData

namespace LeanVM.Guest.CoreMode.Own.pcs_shape

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **The families**: for each function of `RowData.lean`'s `rows`, the residuals over its listed count values that
hold at every row of its kind (`rowFam`). -/
noncomputable def fams : List (FnId × (Fn → CRes → Bool)) := rowFams

end

end LeanVM.Guest.CoreMode.Own.pcs_shape
