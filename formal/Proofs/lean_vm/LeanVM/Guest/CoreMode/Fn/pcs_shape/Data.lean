/-
  LeanVM.Guest.CoreMode.Fn.pcs_shape.Data

  The routing data of the shape record's family (`CoreMode/FnReg.lean`): the callers of the functions it is carried
  to.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Core

namespace LeanVM.Guest.CoreMode.Own.pcs_shape

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **The callers of the functions the shape record is carried to** (`Res.callersM`): `pcs_open` enters level `0`,
the final level and its two loops, which enter the levels between and the glued weights; a level enters its tree,
which enters `pcs_queries` at its base. -/
def glCallers : List (FnId × List FnId) :=
  [(fn_idx% «pcs_open_loop0», [fn_idx% «pcs_open»]),
    (fn_idx% «pcs_open_loop1», [fn_idx% «pcs_open»]),
    (fn_idx% «pcs_level__L1_L6», [fn_idx% «pcs_open»]),
    (fn_idx% «pcs_level__L0_L5», [fn_idx% «pcs_open_loop0»]),
    (fn_idx% «pcs_final», [fn_idx% «pcs_open»]),
    (fn_idx% «pcs_glued», [fn_idx% «pcs_open_loop1»]),
    (fn_idx% «pcs_tree__L1_L6», [fn_idx% «pcs_level__L1_L6»]),
    (fn_idx% «pcs_tree__L0_L5», [fn_idx% «pcs_level__L0_L5», fn_idx% «pcs_final»]),
    (fn_idx% «pcs_queries__L0_L1», [fn_idx% «pcs_tree__L0_L5»]),
    (fn_idx% «pcs_queries__L0_L2», [fn_idx% «pcs_tree__L0_L5»]),
    (fn_idx% «pcs_queries__L0_L3», [fn_idx% «pcs_tree__L0_L5»]),
    (fn_idx% «pcs_queries__L0_L4», [fn_idx% «pcs_tree__L0_L5»]),
    (fn_idx% «pcs_queries__L1_L1», [fn_idx% «pcs_tree__L1_L6»]),
    (fn_idx% «pcs_queries__L1_L2», [fn_idx% «pcs_tree__L1_L6»]),
    (fn_idx% «pcs_queries__L1_L3», [fn_idx% «pcs_tree__L1_L6»]),
    (fn_idx% «pcs_queries__L1_L4», [fn_idx% «pcs_tree__L1_L6»])]

end

end LeanVM.Guest.CoreMode.Own.pcs_shape
