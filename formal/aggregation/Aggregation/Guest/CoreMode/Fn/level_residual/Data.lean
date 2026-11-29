/-
  Aggregation.Guest.CoreMode.Fn.level_residual.Data

  `level_residual`'s own routing data (`CoreMode/FnReg.lean`): the exponent bounds of its query counts `batches_g`, `rest_g`, which `open_stacked` binds per rate (`level_rate`), carried down from its callers (`CoreMode.carryExpB`).
-/

module

public meta import Aggregation.Guest.CoreRef
public import Aggregation.Guest.Data.NameStrings
public import Aggregation.Guest.Renumber
public import Aggregation.Guest.CoreMode.Fam.ParamRef
import Aggregation.Guest.Data.Source

namespace LeanVM.Guest.CoreMode.Own.level_residual

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- Its specializations whose counts are carried. -/
def fns : List FnId :=
  [fn_idx% «level_residual__L10_L4_L2»,
    fn_idx% «level_residual__L11_L4_L2»,
    fn_idx% «level_residual__L12_L4_L2»,
    fn_idx% «level_residual__L13_L4_L2»,
    fn_idx% «level_residual__L14_L4_L2»,
    fn_idx% «level_residual__L14_L6_L3»,
    fn_idx% «level_residual__L15_L4_L2»,
    fn_idx% «level_residual__L15_L6_L3»,
    fn_idx% «level_residual__L16_L4_L2»,
    fn_idx% «level_residual__L16_L6_L3»,
    fn_idx% «level_residual__L17_L4_L2»,
    fn_idx% «level_residual__L17_L6_L3»,
    fn_idx% «level_residual__L18_L4_L2»,
    fn_idx% «level_residual__L18_L6_L3»,
    fn_idx% «level_residual__L19_L4_L2»,
    fn_idx% «level_residual__L19_L6_L3»,
    fn_idx% «level_residual__L20_L4_L2»,
    fn_idx% «level_residual__L20_L6_L3»,
    fn_idx% «level_residual__L21_L6_L3»,
    fn_idx% «level_residual__L22_L6_L3»,
    fn_idx% «level_residual__L23_L6_L3»,
    fn_idx% «level_residual__L24_L6_L3»,
    fn_idx% «level_residual__L6_L4_L2»,
    fn_idx% «level_residual__L7_L4_L2»,
    fn_idx% «level_residual__L8_L4_L2»,
    fn_idx% «level_residual__L9_L4_L2»]

/-- **Its carried exponent bounds**: callee, parameter, lower and upper bound, every call site passing a value its
caller pins so (`open_stacked`, from its rates' constants). -/
def expCarry : List (FnId × ℕ × ℕ × ℕ) :=
  ((fns).map fun k ↦ (k, param% level_residual "batches_g", 0, 268435456)) ++
    ((fns).map fun k ↦ (k, param% level_residual "rest_g", 0, 268435456))

/-- **Its exponent facts**, the carried bounds' upper ones. -/
def expFacts : List (FnId × ℕ × Option ℕ × ℕ) :=
  ((fns).map fun k ↦ (k, param% level_residual "batches_g", none, 268435456)) ++
    ((fns).map fun k ↦ (k, param% level_residual "rest_g", none, 268435456))

end

end LeanVM.Guest.CoreMode.Own.level_residual
