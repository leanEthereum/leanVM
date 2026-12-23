/-
  LeanVM.Guest.CoreMode.Fn.pcs_shape.Fam

  The residual families of the functions that read the leanPCS shape record (`CoreMode/FnReg.lean`):
  the rows families, and the cursor families of those that read the opening's stream.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fn.pcs_shape.RowData
public import LeanVM.Guest.CoreMode.Fn.pcs_shape.CursorData

namespace LeanVM.Guest.CoreMode.Own.pcs_shape

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **The families**: for each function of `RowData.lean`'s `rows`, the residuals over its listed
count values that hold at every row of its kind (`rowFam`). -/
noncomputable def fams : List (FnId × (Fn → CRes → Bool)) := rowFams

/-- **The linked stream's families** (`CoreMode.lkFam`): the levels' cursor families (`curFams`);
none of the levels' loop and of `pcs_open`, which read nothing through the stream but enter
functions that do. -/
noncomputable def lkFams : List (FnId × (Fn → ℕ → CRes → Bool)) :=
  curFams ++
      [(fn_idx% «pcs_open_loop0», fun _ _ _ ↦ false), (fn_idx% «pcs_open», fun _ _ _ ↦ false)]

end

end LeanVM.Guest.CoreMode.Own.pcs_shape
