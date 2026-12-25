/-
  LeanVM.Guest.CoreMode.Fn.level_residual.Data

  `level_residual`'s own routing data (`CoreMode/FnReg.lean`): the exponent bounds of its query
  counts `batches_g`, `rest_g`, which `open_stacked` binds per rate (`level_rate`), carried down
  from its callers (`CoreMode.carryExpB`).
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.ParamRef
import LeanVM.Guest.Program.StackedWhirOpening
public import LeanVM.Core

namespace LeanVM.Guest.CoreMode.Own.level_residual

open LeanVM.Core LeanVM.Guest

@[expose] public section

/-- Its specializations whose counts are carried. -/
def fns : List FnId :=
  [fn_idx% «level_residual__L10»,
    fn_idx% «level_residual__L11»,
    fn_idx% «level_residual__L12»,
    fn_idx% «level_residual__L13»,
    fn_idx% «level_residual__L14»,
    fn_idx% «level_residual__L15»,
    fn_idx% «level_residual__L16»,
    fn_idx% «level_residual__L17»,
    fn_idx% «level_residual__L18»,
    fn_idx% «level_residual__L19»,
    fn_idx% «level_residual__L20»,
    fn_idx% «level_residual__L21»,
    fn_idx% «level_residual__L22»,
    fn_idx% «level_residual__L23»,
    fn_idx% «level_residual__L24»,
    fn_idx% «level_residual__L25»,
    fn_idx% «level_residual__L26»,
    fn_idx% «level_residual__L6»,
    fn_idx% «level_residual__L7»,
    fn_idx% «level_residual__L8»,
    fn_idx% «level_residual__L9»]

/-- **Its carried exponent bounds**: callee, parameter, lower and upper bound, every call site
passing a value its caller pins so (`open_stacked`, from its rates' constants). -/
def expCarry : List (FnId × ℕ × ℕ × ℕ) :=
  ((fns).map fun k ↦ (k, param% level_residual "batches_g", 0, 268435456)) ++
    ((fns).map fun k ↦ (k, param% level_residual "rest_g", 0, 268435456))

/-- **Its exponent facts**, the carried bounds' upper ones. -/
def expFacts : List (FnId × ℕ × Option ℕ × ℕ) :=
  ((fns).map fun k ↦ (k, param% level_residual "batches_g", none, 268435456)) ++
    ((fns).map fun k ↦ (k, param% level_residual "rest_g", none, 268435456))

end

end LeanVM.Guest.CoreMode.Own.level_residual
