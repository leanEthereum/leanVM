/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_pack.Data

  `lean_pcs_pack`'s own routing data (`CoreMode/FnReg.lean`): its semantic contract, the lanes it reads
  (`CoreMode/Fam/HashSemDefs.lean`), and the exponent bound of its number of cells `n_g`, carried
  down from its caller (`CoreMode.carryExpB`).
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.ParamRef
public import LeanVM.Guest.GuestConst
public import LeanVM.Guest.CoreMode.Fam.HashSemDefs
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Program.LeanPcsClaim

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_pack

open LeanVM.Guest LeanVM.Core

@[expose] public section

/-- **Its semantic contract** (`FnReg.semOf`): the lanes it reads (`leanPcsPackSem`). -/
def sems : List (FnId × SemC) := [(fn_idx% «lean_pcs_pack», leanPcsPackSem)]

/-- **Its obligations are proved by hand** (`CoreMode.semB`): the two strands of the lanes exempt at
entry. -/
def semFns : List (FnId × (CRun → Bool) × (CRun → Bool)) :=
    [(fn_idx% «lean_pcs_pack», packXpre, fun _ ↦ false)]

/-- **Its carried exponent bound**: callee, parameter, lower and upper bound: `n_g = g^n`,
`n ≤ LEAN_PCS_STMT_CELLS`, its call site passing a value its caller pins so. -/
def expCarry : List (FnId × ℕ × ℕ × ℕ) :=
  [(fn_idx% «lean_pcs_pack», param% lean_pcs_pack "n_g", 0, guest_const% LEAN_PCS_STMT_CELLS + 1)]

/-- **Its exponent fact**, the carried bound's upper one. -/
def expFacts : List (FnId × ℕ × Option ℕ × ℕ) :=
  [(fn_idx% «lean_pcs_pack», param% lean_pcs_pack "n_g", none, guest_const% LEAN_PCS_STMT_CELLS + 1)]

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_pack
