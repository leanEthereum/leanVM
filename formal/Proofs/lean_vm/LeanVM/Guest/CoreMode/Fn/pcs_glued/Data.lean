/-
  LeanVM.Guest.CoreMode.Fn.pcs_glued.Data

  `pcs_glued`'s own routing data (`CoreMode/FnReg.lean`): its semantic contract and its loop's
  (`CoreMode/Fam/PcsGluedDefs.lean`), the runs it may have exempt at entry, its ghost words, and the exponent bound
  its call of `pcs_basis_row` carries.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.PcsGluedDefs
public import LeanVM.Guest.CoreMode.Fam.PcsGluedXpre
public import LeanVM.Guest.CoreMode.Fam.ParamRef
public import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Program.LeanPcsOpenings
import LeanVM.Guest.GuestConst

namespace LeanVM.Guest.CoreMode.Own.pcs_glued

open LeanVM.Guest LeanVM.Core LeanVM.Guest.CoreMode

@[expose] public section

/-- **The semantic contracts** (`FnReg.semOf`): `pcs_glued`'s, the cells it reads at loaded counts,
and its loop's, `pcs_open_loop1`, the same at each level from its counter on. -/
def sems : List (FnId × SemC) :=
  [(fn_idx% «pcs_glued», gluedSem), (fn_idx% «pcs_open_loop1», gluedLoopSem)]

/-- **Their obligations are proved by hand** (`CoreMode.semB`): `pcs_glued` with the runs over its
loaded words exempt at entry (`gluedXpre`), its loop with no run exempt. -/
def semFns : List (FnId × (CRun → Bool) × (CRun → Bool)) :=
  [(fn_idx% «pcs_glued», gluedXpre, fun _ ↦ false),
      (fn_idx% «pcs_open_loop1», (fun _ ↦ false), fun _ ↦ false)]

/-- **`pcs_glued`'s ghost words** (`CoreMode.vgK`), values of its body: the five words it loads
(`gluedVg`). The cells read through them are the semantic precondition's (`CFun.xpre`). -/
def vgLoops : List (FnId × List ℕ) := [(fn_idx% «pcs_glued», gluedVg)]

/-- **`pcs_basis_row`'s carried exponent bound**: callee, parameter, lower and upper bound, its one call site passing
the count of challenges `pcs_glued` range checks against `g^PCS_MU_CAP`. -/
def expCarry : List (FnId × ℕ × ℕ × ℕ) :=
  [(fn_idx% «pcs_basis_row», param% pcs_basis_row "mu_g", 0, guest_const% PCS_MU_CAP)]

end

end LeanVM.Guest.CoreMode.Own.pcs_glued
