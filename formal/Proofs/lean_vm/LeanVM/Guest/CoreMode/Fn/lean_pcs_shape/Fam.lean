/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.Fam

  The residual families of the functions that read the leanPCS shape record (`CoreMode/FnReg.lean`):
  the rows families, and the cursor families of those that read the opening proof's stream.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.RowData
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.CursorData

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_shape

open LeanVM.Guest LeanVM.Core

@[expose] public section

/-- **The families**: for each function of `RowData.lean`'s `rows`, the residuals over its listed
count values that hold at every row of its kind (`rowFam`). -/
noncomputable def fams : List (FnId × (Fn → CRes → Bool)) := rowFams

/-- **The passed stream's families** (`CoreMode.lkFam`): the levels' cursor families (`curFams`);
none of the levels' loop, which reads nothing through the stream but passes it on to its level. -/
noncomputable def lkFams : List (FnId × (Fn → ℕ → CRes → Bool)) :=
  curFams ++ [(fn_idx% «lean_pcs_open_loop0», fun _ _ _ ↦ false)]

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_shape
