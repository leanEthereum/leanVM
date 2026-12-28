/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.RowData

  The rows family's data: for each function that reads the shape record, the kind of rows it can be
  at and its listed count values.
-/

module

public meta import LeanVM.Guest.CoreRef
import LeanVM.Guest.ValRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.ParamRef
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.RowDefs
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Data.ValNames.lean_pcs_level__L
import LeanVM.Guest.Data.ValNames.lean_pcs_final
import LeanVM.Guest.Data.ValNames.lean_pcs_glued
import LeanVM.Guest.Data.ValNames.lean_pcs_open
import LeanVM.Guest.Program.LeanPcsOpeningProofs

/-!
# The functions of the rows family

A listed value is a value number of the function with the code of the row's field its exponent is
(`RowDefs.lean`'s `rowFields`). `rows` is what the Python mirror reads (`fn/lean_pcs_shape.py`'s
`row_fam`). The loads and products say how each listed value comes from the record, for
`RowFns.lean`'s proofs.
-/

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_shape

open LeanVM.Guest LeanVM.Core

@[expose] public section

/-- A level's values loaded from its cells `ls`: the queries, the squeezes less two, the fold grind,
the pair, the windows less one, the variables left from `LEAN_PCS_LEVEL_MU_MIN`, the cap's depth from
`LEAN_PCS_CAP_MIN`. -/
def levelLoads : List (ℕ × ℕ) :=
  [(valf% «lean_pcs_level» "n_g", 0), (valf% «lean_pcs_level» "stored", 3), (valf% «lean_pcs_level» "grind_g", 5),
    (valf% «lean_pcs_level» "pair", 6), (valf% «lean_pcs_level» "wsel", 7), (valf% «lean_pcs_level» "musel", 9),
    (valf% «lean_pcs_level» "capsel", 11)]

/-- A level's squeezes, `stored · g^2`. -/
def levelProds : List (ℕ × ℕ × ℕ × ℕ) :=
  [(valf% «lean_pcs_level» "sqz_g", 4, valf% «lean_pcs_level» "stored", 2)]

/-- A level's listed values. -/
def levelVals : List (ℕ × ℕ) := levelLoads ++ [(valf% «lean_pcs_level» "sqz_g", 4)]

/-- The final level's values loaded from its cells. -/
def finalLoads : List (ℕ × ℕ) :=
  [(val% «lean_pcs_final» "n_g", 0), (val% «lean_pcs_final» "stored", 3), (val% «lean_pcs_final» "grind_g", 5),
    (val% «lean_pcs_final» "pair", 6), (val% «lean_pcs_final» "wsel", 7), (val% «lean_pcs_final» "capsel", 11)]

/-- The final level's squeezes, `stored · g^2`. -/
def finalProds : List (ℕ × ℕ × ℕ × ℕ) :=
    [(val% «lean_pcs_final» "sqz_g", 4, val% «lean_pcs_final» "stored", 2)]

/-- The final level's listed values, with its parameter `yrsel`. -/
def finalVals : List (ℕ × ℕ) :=
  finalLoads ++ [(val% «lean_pcs_final» "sqz_g", 4), (param% lean_pcs_final "yrsel", 15)]

/-- The glued weights' values loaded from the level's cells. -/
def gluedLoads : List (ℕ × ℕ) :=
  [(val% «lean_pcs_glued» "musel", 9), (val% «lean_pcs_glued» "mu_g", 10), (val% «lean_pcs_glued» "qb", 1),
    (val% «lean_pcs_glued» "qr", 2)]

/-- `lean_pcs_open`'s values loaded from the record's head. -/
def openLoads : List (ℕ × ℕ) :=
  [(val% «lean_pcs_open» "mid", 13), (val% «lean_pcs_open» "yrsel", 15), (val% «lean_pcs_open» "rest", 16)]

/-- `lean_pcs_open`'s last level, `shape[SH_MID] · g`. -/
def openProds : List (ℕ × ℕ × ℕ × ℕ) :=
    [(val% «lean_pcs_open» "last", 14, val% «lean_pcs_open» "mid", 1)]

/-- `lean_pcs_open`'s listed values, with its parameter `nsel`. -/
def openVals : List (ℕ × ℕ) :=
  openLoads ++ [(val% «lean_pcs_open» "last", 14), (param% lean_pcs_open "nsel", 17)]

/-- `lean_pcs_tree`'s count parameters. -/
def treeVals : List (ℕ × ℕ) :=
  [(param% lean_pcs_tree "n_g", 0), (param% lean_pcs_tree "capsel", 11), (param% lean_pcs_tree "wsel", 7)]

/-- **The functions of the rows family**: function, kind of rows, listed values. -/
def rows : List (FnId × ℕ × List (ℕ × ℕ)) :=
  [(fn_idx% «lean_pcs_level__L1_L6», 4, levelVals), (fn_idx% «lean_pcs_level__L0_L5», 5, levelVals),
    (fn_idx% «lean_pcs_final», 3, finalVals), (fn_idx% «lean_pcs_glued», 2, gluedLoads),
    (fn_idx% «lean_pcs_open», 0, openVals), (fn_idx% «lean_pcs_tree__L1_L6», 4, treeVals),
    (fn_idx% «lean_pcs_tree__L0_L5», 6, treeVals)]

/-- **The rows families**, a function each: the residuals that hold at every row of its kind. -/
noncomputable def rowFams : List (FnId × (Fn → CRes → Bool)) :=
  rows.map fun e ↦ (e.1, rowFam e.2.1 e.2.2)

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_shape
