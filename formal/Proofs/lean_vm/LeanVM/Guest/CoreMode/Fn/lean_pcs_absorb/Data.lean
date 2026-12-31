/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_absorb.Data

  `lean_pcs_absorb`'s own routing data (`CoreMode/FnReg.lean`): the exponent bound of its number of pairs
  `pairs_g`, which its range check gives.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.ParamRef
public import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
public import LeanVM.Core
import LeanVM.Guest.Program.LeanPcsClaim

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_absorb

open LeanVM.Guest LeanVM.Core

@[expose] public section

/-- **Its exponent fact**: `pairs_g = g^p`, `p ≤ LEAN_PCS_MAX_BLOCK_PAIRS`. -/
def expFacts : List (FnId × ℕ × Option ℕ × ℕ) :=
  [(fn_idx% «lean_pcs_absorb», param% lean_pcs_absorb "pairs_g", none, guest_const% LEAN_PCS_MAX_BLOCK_PAIRS + 1)]

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_absorb
