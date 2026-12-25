/-
  LeanVM.Guest.CoreMode.Fn.level_residual_sum.Data

  `level_residual_sum`'s own routing data (`CoreMode/FnReg.lean`): the exponent bounds of its query
  counts `batches_g`, `rest_g`, carried down from `level_residual_slow` (`CoreMode.carryExpB`).
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.ParamRef
import LeanVM.Guest.Program.StackedWhirOpening
public import LeanVM.Core

namespace LeanVM.Guest.CoreMode.Own.level_residual_sum

open LeanVM.Core LeanVM.Guest

@[expose] public section

/-- Its specializations. -/
def fns : List FnId :=
  [fn_idx% «level_residual_sum__L12_L2_L105»,
    fn_idx% «level_residual_sum__L12_L3_L120»,
    fn_idx% «level_residual_sum__L12_L4_L136»,
    fn_idx% «level_residual_sum__L12_L5_L153»,
    fn_idx% «level_residual_sum__L16_L2_L171»,
    fn_idx% «level_residual_sum__L16_L3_L190»,
    fn_idx% «level_residual_sum__L16_L4_L210»,
    fn_idx% «level_residual_sum__L16_L5_L231»,
    fn_idx% «level_residual_sum__L20_L2_L253»,
    fn_idx% «level_residual_sum__L20_L3_L276»,
    fn_idx% «level_residual_sum__L20_L4_L300»,
    fn_idx% «level_residual_sum__L20_L5_L325»,
    fn_idx% «level_residual_sum__L24_L2_L351»,
    fn_idx% «level_residual_sum__L4_L2_L21»,
    fn_idx% «level_residual_sum__L4_L3_L28»,
    fn_idx% «level_residual_sum__L4_L4_L36»,
    fn_idx% «level_residual_sum__L4_L5_L45»,
    fn_idx% «level_residual_sum__L8_L2_L55»,
    fn_idx% «level_residual_sum__L8_L3_L66»,
    fn_idx% «level_residual_sum__L8_L4_L78»,
    fn_idx% «level_residual_sum__L8_L5_L91»]

/-- **Its carried exponent bounds**: callee, parameter, lower and upper bound, every call site
passing a parameter whose bound its caller carries (`level_residual_slow`'s, `CoreMode.paramExpB`).
-/
def expCarry : List (FnId × ℕ × ℕ × ℕ) :=
  ((fns).map fun k ↦ (k, param% level_residual_sum "batches_g", 0, 268435456)) ++
    ((fns).map fun k ↦ (k, param% level_residual_sum "rest_g", 0, 268435456))

/-- **Its exponent facts**, the carried bounds' upper ones. -/
def expFacts : List (FnId × ℕ × Option ℕ × ℕ) :=
  ((fns).map fun k ↦ (k, param% level_residual_sum "batches_g", none, 268435456)) ++
    ((fns).map fun k ↦ (k, param% level_residual_sum "rest_g", none, 268435456))

end

end LeanVM.Guest.CoreMode.Own.level_residual_sum
