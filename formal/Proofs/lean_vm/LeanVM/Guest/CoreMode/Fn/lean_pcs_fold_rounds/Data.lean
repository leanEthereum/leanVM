/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_fold_rounds.Data

  `lean_pcs_fold_rounds`' own routing data (`CoreMode/FnReg.lean`): the exponent bound of its number of
  rounds `rounds_g`, which `lean_pcs_level` and `lean_pcs_final` pass as a constant power, carried down from
  its callers (`CoreMode.carryExpB`).
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.ParamRef
import LeanVM.Guest.Data.Consts
public import LeanVM.Core
import LeanVM.Guest.Program.LeanPcsOpeningProofs

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_fold_rounds

open LeanVM.Guest LeanVM.Core

@[expose] public section

/-- Its specializations, one per number of grinding bits. -/
def fns : List FnId :=
  [fn_idx% «lean_pcs_fold_rounds__L0»,
    fn_idx% «lean_pcs_fold_rounds__L1»,
    fn_idx% «lean_pcs_fold_rounds__L2»,
    fn_idx% «lean_pcs_fold_rounds__L3»,
    fn_idx% «lean_pcs_fold_rounds__L4»,
    fn_idx% «lean_pcs_fold_rounds__L5»,
    fn_idx% «lean_pcs_fold_rounds__L6»,
    fn_idx% «lean_pcs_fold_rounds__L7»,
    fn_idx% «lean_pcs_fold_rounds__L8»,
    fn_idx% «lean_pcs_fold_rounds__L9»,
    fn_idx% «lean_pcs_fold_rounds__L10»,
    fn_idx% «lean_pcs_fold_rounds__L11»,
    fn_idx% «lean_pcs_fold_rounds__L12»,
    fn_idx% «lean_pcs_fold_rounds__L13»,
    fn_idx% «lean_pcs_fold_rounds__L14»,
    fn_idx% «lean_pcs_fold_rounds__L15»,
    fn_idx% «lean_pcs_fold_rounds__L16»]

/-- **Its carried exponent bounds**: callee, parameter, lower and upper bound, every call site
passing a value its caller pins so. -/
def expCarry : List (FnId × ℕ × ℕ × ℕ) :=
  ((fns).map fun k ↦ (k, param% lean_pcs_fold_rounds "rounds_g", 0, 64))

/-- **Its exponent facts**, the carried bounds' upper ones. -/
def expFacts : List (FnId × ℕ × Option ℕ × ℕ) :=
  ((fns).map fun k ↦ (k, param% lean_pcs_fold_rounds "rounds_g", none, 64))

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_fold_rounds
