/-
  LeanVM.Guest.CoreMode.Fn.level_residual_slow.Data

  `level_residual_slow`'s own routing data (`CoreMode/FnReg.lean`): the exponent bounds of its query counts `batches_g`, `rest_g`, which `open_stacked` binds per rate (`level_rate`) and it passes to its sum (`CoreMode.carryExpB`).
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Renumber
public import LeanVM.Guest.CoreMode.Fam.ParamRef
import LeanVM.Guest.Data.Source

namespace LeanVM.Guest.CoreMode.Own.level_residual_slow

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- Its specializations. -/
def names : List String :=
  [name% «level_residual_slow__L12_L2_L105»,
    name% «level_residual_slow__L12_L3_L120»,
    name% «level_residual_slow__L12_L4_L136»,
    name% «level_residual_slow__L12_L5_L153»,
    name% «level_residual_slow__L16_L2_L171»,
    name% «level_residual_slow__L16_L3_L190»,
    name% «level_residual_slow__L16_L4_L210»,
    name% «level_residual_slow__L16_L5_L231»,
    name% «level_residual_slow__L20_L2_L253»,
    name% «level_residual_slow__L20_L3_L276»,
    name% «level_residual_slow__L20_L4_L300»,
    name% «level_residual_slow__L4_L2_L21»,
    name% «level_residual_slow__L4_L3_L28»,
    name% «level_residual_slow__L4_L4_L36»,
    name% «level_residual_slow__L4_L5_L45»,
    name% «level_residual_slow__L8_L2_L55»,
    name% «level_residual_slow__L8_L3_L66»,
    name% «level_residual_slow__L8_L4_L78»,
    name% «level_residual_slow__L8_L5_L91»]

/-- **Its carried exponent bounds**: callee, parameter, lower and upper bound, every call site passing a value its caller pins so (`open_stacked`, from its rates' constants). -/
def expCarry : List (String × ℕ × ℕ × ℕ) :=
  ((names).map fun k ↦ (k, param% level_residual_slow "batches_g", 0, 268435456)) ++
    ((names).map fun k ↦ (k, param% level_residual_slow "rest_g", 0, 268435456))

end

end LeanVM.Guest.CoreMode.Own.level_residual_slow
