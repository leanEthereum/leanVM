/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_basis_row.Data

  `lean_pcs_basis_row`'s own routing data (`CoreMode/FnReg.lean`): the exponent bound of its count of
  challenges `mu_g`, which `lean_pcs_glued` range checks against `g^LEAN_PCS_MU_CAP` before it passes it,
  carried down from that caller (`CoreMode.carryExpB`).
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.ParamRef
public import LeanVM.Guest.Data.Consts
public import LeanVM.Core
import LeanVM.Guest.Program.LeanPcsOpeningProofs
import LeanVM.Guest.GuestConst

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_basis_row

open LeanVM.Guest LeanVM.Core

@[expose] public section

/-- **Its carried exponent bound**: callee, parameter, lower and upper bound, its one call site
passing a value its caller range checks (`lean_pcs_glued`). -/
def expCarry : List (FnId × ℕ × ℕ × ℕ) :=
  [(fn_idx% «lean_pcs_basis_row», param% lean_pcs_basis_row "mu_g", 0, guest_const% LEAN_PCS_MU_CAP)]

/-- **Its exponent fact**, the carried bound's upper one. -/
def expFacts : List (FnId × ℕ × Option ℕ × ℕ) :=
  [(fn_idx% «lean_pcs_basis_row», param% lean_pcs_basis_row "mu_g", none, guest_const% LEAN_PCS_MU_CAP)]

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_basis_row
