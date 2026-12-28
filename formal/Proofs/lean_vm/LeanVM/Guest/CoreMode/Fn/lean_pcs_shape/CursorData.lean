/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.CursorData

  The cursor family's data: for each level function of a leanPCS opening proof, the kind of rows it
  can be at, its listed count values and its cursor values.
-/

module

public meta import LeanVM.Guest.CoreRef
import LeanVM.Guest.ValRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.RowData
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.CursorDefs
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Data.ValNames.lean_pcs_level__L
import LeanVM.Guest.Data.ValNames.lean_pcs_final

/-!
# The functions of the cursor family

A cursor value is a value number of the function with the code of its offset at the row
(`CursorDefs.lean`'s `curField`): `0` the cursor the function loads from its record, `1` the one its
fold rounds return, `2` the one the final polynomial's message returns. `curVals` is what the Python
mirror reads (`fn/lean_pcs_shape.py`'s `cur_fam`).
-/

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_shape

open LeanVM.Guest LeanVM.Core

@[expose] public section

/-- A level's cursor values: the one it loads from its record, the one its fold rounds return. -/
def levelCurs : List (ℕ × ℕ) :=
  [(valf% «lean_pcs_level» "cursor@1", 0), (valf% «lean_pcs_level» "cursor@2", 1)]

/-- The final level's cursor values: also the one the final polynomial's message returns. -/
def finalCurs : List (ℕ × ℕ) :=
  [(val% «lean_pcs_final» "cursor@1", 0), (val% «lean_pcs_final» "cursor@2", 1),
      (val% «lean_pcs_final» "cursor@3", 2)]

/-- **The functions of the cursor family**, each with its cursor values. Its kind of rows and its
listed counts are the rows family's (`RowData.lean`'s `rows`). -/
def curVals : List (FnId × List (ℕ × ℕ)) :=
  [(fn_idx% «lean_pcs_level__L1_L6», levelCurs), (fn_idx% «lean_pcs_level__L0_L5», levelCurs),
    (fn_idx% «lean_pcs_final», finalCurs)]

/-- **The cursor families**, a function each: the residuals that hold at every row of its kind, the
stream's word the value `v`. -/
noncomputable def curFams : List (FnId × (Fn → ℕ → CRes → Bool)) :=
  curVals.map fun e ↦ (e.1, fun fn v r ↦ match rows.lookup e.1 with
    | some kv => curFam v kv.1 kv.2 e.2 fn r
    | none => false)

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_shape
