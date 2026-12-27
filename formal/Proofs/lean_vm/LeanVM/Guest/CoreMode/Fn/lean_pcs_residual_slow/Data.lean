/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_residual_slow.Data

  `lean_pcs_residual_slow`'s own routing data (`CoreMode/FnReg.lean`): the exponent bounds of its query
  counts `batches_g`, `rest_g`, which `lean_pcs_glued` range checks and it passes to
  `level_residual_slow` (`CoreMode.carryExpB`).
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.ParamRef
import LeanVM.Guest.Data.Consts
public import LeanVM.Core
import LeanVM.Guest.Program.LeanPcsOpeningProofs

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_residual_slow

open LeanVM.Guest LeanVM.Core

@[expose] public section

/-- Its specializations. -/
def fns : List FnId :=
  [fn_idx% «lean_pcs_residual_slow__L10_L2»,
    fn_idx% «lean_pcs_residual_slow__L11_L3»,
    fn_idx% «lean_pcs_residual_slow__L12_L4»,
    fn_idx% «lean_pcs_residual_slow__L13_L5»,
    fn_idx% «lean_pcs_residual_slow__L14_L2»,
    fn_idx% «lean_pcs_residual_slow__L15_L3»,
    fn_idx% «lean_pcs_residual_slow__L16_L4»,
    fn_idx% «lean_pcs_residual_slow__L17_L5»,
    fn_idx% «lean_pcs_residual_slow__L18_L2»,
    fn_idx% «lean_pcs_residual_slow__L19_L3»,
    fn_idx% «lean_pcs_residual_slow__L20_L4»,
    fn_idx% «lean_pcs_residual_slow__L21_L5»,
    fn_idx% «lean_pcs_residual_slow__L22_L2»,
    fn_idx% «lean_pcs_residual_slow__L23_L3»,
    fn_idx% «lean_pcs_residual_slow__L24_L4»,
    fn_idx% «lean_pcs_residual_slow__L25_L5»,
    fn_idx% «lean_pcs_residual_slow__L26_L2»,
    fn_idx% «lean_pcs_residual_slow__L6_L2»,
    fn_idx% «lean_pcs_residual_slow__L7_L3»,
    fn_idx% «lean_pcs_residual_slow__L8_L4»,
    fn_idx% «lean_pcs_residual_slow__L9_L5»]

/-- **Its carried exponent bounds**: callee, parameter, lower and upper bound, every call site
passing a value its caller pins so (`lean_pcs_glued`, by its range checks). -/
def expCarry : List (FnId × ℕ × ℕ × ℕ) :=
  ((fns).map fun k ↦ (k, param% lean_pcs_residual_slow "batches_g", 0, 268435456)) ++
    ((fns).map fun k ↦ (k, param% lean_pcs_residual_slow "rest_g", 0, 268435456))

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_residual_slow
