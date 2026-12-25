/-
  LeanVM.Guest.CoreMode.Fn.pcs_shape.RowData

  The rows family's data: for each function that reads the shape record, the kind of rows it can be
  at and its listed count values.
-/

module

public meta import LeanVM.Guest.CoreRef
import LeanVM.Guest.ValRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.ParamRef
public import LeanVM.Guest.CoreMode.Fn.pcs_shape.RowDefs
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Data.ValNames.pcs_level__L
import LeanVM.Guest.Data.ValNames.pcs_final
import LeanVM.Guest.Data.ValNames.pcs_glued
import LeanVM.Guest.Data.ValNames.pcs_open
import LeanVM.Guest.Program.LeanPcsOpenings

/-!
# The functions of the rows family

A listed value is a value number of the function with the code of the row's field its exponent is
(`RowDefs.lean`'s `rowFields`). `rows` is what the Python mirror reads (`fn/pcs_shape.py`'s
`row_fam`). The loads and products say how each listed value comes from the record, for
`RowFns.lean`'s proofs.
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_shape

open LeanVM.Guest LeanVM.Core

@[expose] public section

/-- A level's values loaded from its cells `ls`: the queries, the squeezes less two, the fold grind,
the pair, the windows less one, the variables left from `PCS_LEVEL_MU_MIN`, the cap's depth from
`PCS_CAP_MIN`. -/
def levelLoads : List (ℕ × ℕ) :=
  [(valf% «pcs_level» "n_g", 0), (valf% «pcs_level» "stored", 3), (valf% «pcs_level» "grind_g", 5),
    (valf% «pcs_level» "pair", 6), (valf% «pcs_level» "wsel", 7), (valf% «pcs_level» "musel", 9),
    (valf% «pcs_level» "r0~3", 11)]

/-- A level's squeezes, `stored · g^2`. -/
def levelProds : List (ℕ × ℕ × ℕ × ℕ) :=
  [(valf% «pcs_level» "fs0@3~3", 4, valf% «pcs_level» "stored", 2)]

/-- A level's listed values. -/
def levelVals : List (ℕ × ℕ) := levelLoads ++ [(valf% «pcs_level» "fs0@3~3", 4)]

/-- The final level's values loaded from its cells. -/
def finalLoads : List (ℕ × ℕ) :=
  [(val% «pcs_final» "n_g", 0), (val% «pcs_final» "stored", 3), (val% «pcs_final» "grind_g", 5),
    (val% «pcs_final» "pair", 6), (val% «pcs_final» "wsel", 7), (val% «pcs_final» "r0~3", 11)]

/-- The final level's squeezes, `stored · g^2`. -/
def finalProds : List (ℕ × ℕ × ℕ × ℕ) :=
    [(val% «pcs_final» "fs0@4~2", 4, val% «pcs_final» "stored", 2)]

/-- The final level's listed values, with its parameter `yrsel`. -/
def finalVals : List (ℕ × ℕ) :=
  finalLoads ++ [(val% «pcs_final» "fs0@4~2", 4), (param% pcs_final "yrsel", 15)]

/-- The glued weights' values loaded from the level's cells. -/
def gluedLoads : List (ℕ × ℕ) :=
  [(val% «pcs_glued» "musel", 9), (val% «pcs_glued» "mu_g", 10), (val% «pcs_glued» "qb", 1),
    (val% «pcs_glued» "qr", 2)]

/-- `pcs_open`'s values loaded from the record's head. -/
def openLoads : List (ℕ × ℕ) :=
  [(val% «pcs_open» "s21#0", 13), (val% «pcs_open» "claim~20", 15), (val% «pcs_open» "rest", 16)]

/-- `pcs_open`'s last level, `shape[SH_MID] · g`. -/
def openProds : List (ℕ × ℕ × ℕ × ℕ) :=
    [(val% «pcs_open» "final[0]", 14, val% «pcs_open» "s21#0", 1)]

/-- `pcs_open`'s listed values, with its parameter `nsel`. -/
def openVals : List (ℕ × ℕ) :=
  openLoads ++ [(val% «pcs_open» "final[0]", 14), (param% pcs_open "nsel", 17)]

/-- `pcs_tree`'s count parameters. -/
def treeVals : List (ℕ × ℕ) :=
  [(param% pcs_tree "n_g", 0), (param% pcs_tree "capsel", 11), (param% pcs_tree "wsel", 7)]

/-- **The functions of the rows family**: function, kind of rows, listed values. -/
def rows : List (FnId × ℕ × List (ℕ × ℕ)) :=
  [(fn_idx% «pcs_level__L1_L6», 4, levelVals), (fn_idx% «pcs_level__L0_L5», 5, levelVals),
    (fn_idx% «pcs_final», 3, finalVals), (fn_idx% «pcs_glued», 2, gluedLoads),
    (fn_idx% «pcs_open», 0, openVals), (fn_idx% «pcs_tree__L1_L6», 4, treeVals),
    (fn_idx% «pcs_tree__L0_L5», 6, treeVals)]

/-- **The rows families**, a function each: the residuals that hold at every row of its kind. -/
noncomputable def rowFams : List (FnId × (Fn → CRes → Bool)) :=
  rows.map fun e ↦ (e.1, rowFam e.2.1 e.2.2)

end

end LeanVM.Guest.CoreMode.Own.pcs_shape
