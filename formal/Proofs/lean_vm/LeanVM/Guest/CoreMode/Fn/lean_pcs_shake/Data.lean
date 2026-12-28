/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_shake.Data

  `lean_pcs_shake`'s own routing data (`CoreMode/FnReg.lean`): its semantic contract, the message's cells
  (`CoreMode/Fam/HashSemDefs.lean`), with its tails', and the exponent bound of its number of pairs
  `pairs_g`.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.ParamRef
public import LeanVM.Guest.GuestConst
public import LeanVM.Guest.CoreMode.Fam.HashSemDefs
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Program.LeanPcsClaim

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_shake

open LeanVM.Guest LeanVM.Core

@[expose] public section

/-- Its tails `lean_pcs_shake_tail__L{s}`, in the order of its dispatch on `sel`. -/
def tails : List FnId :=
  [fn_idx% «lean_pcs_shake_tail__L0», fn_idx% «lean_pcs_shake_tail__L1», fn_idx% «lean_pcs_shake_tail__L2»,
    fn_idx% «lean_pcs_shake_tail__L3», fn_idx% «lean_pcs_shake_tail__L4», fn_idx% «lean_pcs_shake_tail__L5»,
    fn_idx% «lean_pcs_shake_tail__L6», fn_idx% «lean_pcs_shake_tail__L7», fn_idx% «lean_pcs_shake_tail__L8»,
    fn_idx% «lean_pcs_shake_tail__L9», fn_idx% «lean_pcs_shake_tail__L10», fn_idx% «lean_pcs_shake_tail__L11»,
    fn_idx% «lean_pcs_shake_tail__L12», fn_idx% «lean_pcs_shake_tail__L13», fn_idx% «lean_pcs_shake_tail__L14»,
    fn_idx% «lean_pcs_shake_tail__L15», fn_idx% «lean_pcs_shake_tail__L16», fn_idx% «lean_pcs_shake_tail__L17»]

/-- **Its semantic contracts** (`FnReg.semOf`): its own (`leanPcsShakeSem`) and each tail's
(`shakeTailSem`). -/
def sems : List (FnId × SemC) :=
  (fn_idx% «lean_pcs_shake», leanPcsShakeSem) :: tails.zipIdx.map fun p ↦ (p.1, shakeTailSem p.2)

/-- **Their obligations are proved by hand** (`CoreMode.semB`): the function with the pairs' cells
exempt at entry, each tail with the cells it reads. -/
def semFns : List (FnId × (CRun → Bool) × (CRun → Bool)) :=
  (fn_idx% «lean_pcs_shake», hashXpre, fun _ ↦ false) :: tails.zipIdx.map fun p ↦
      (p.1, tailXpre p.2, fun _ ↦ false)

/-- **Its exponent fact**: `pairs_g = g^p`, `p ≤ LEAN_PCS_MAX_BLOCK_PAIRS`, which `lean_pcs_absorb` range
checks. -/
def expFacts : List (FnId × ℕ × Option ℕ × ℕ) :=
  [(fn_idx% «lean_pcs_shake», param% lean_pcs_shake "pairs_g", none, guest_const% LEAN_PCS_MAX_BLOCK_PAIRS + 1)]

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_shake
