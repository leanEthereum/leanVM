/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_glued.Data

  `lean_pcs_glued`'s own routing data (`CoreMode/FnReg.lean`): its semantic contract and its loop's
  (`CoreMode/Fam/LeanPcsGluedDefs.lean`), the runs it may have exempt at entry, its ghost words.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.LeanPcsGluedDefs
public import LeanVM.Guest.CoreMode.Fam.LeanPcsGluedXpre

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_glued

open LeanVM.Guest LeanVM.Core LeanVM.Guest.CoreMode

@[expose] public section

/-- **The semantic contracts** (`FnReg.semOf`): `lean_pcs_glued`'s, the cells it reads at loaded counts,
and its loop's, `lean_pcs_open_loop1`, the same at each level from its counter on. -/
def sems : List (FnId × SemC) :=
  [(fn_idx% «lean_pcs_glued», gluedSem), (fn_idx% «lean_pcs_open_loop1», gluedLoopSem)]

/-- **Their obligations are proved by hand** (`CoreMode.semB`): `lean_pcs_glued` with the runs over its
loaded words exempt at entry (`gluedXpre`), its loop with no run exempt. -/
def semFns : List (FnId × (CRun → Bool) × (CRun → Bool)) :=
  [(fn_idx% «lean_pcs_glued», gluedXpre, fun _ ↦ false),
      (fn_idx% «lean_pcs_open_loop1», (fun _ ↦ false), fun _ ↦ false)]

/-- **`lean_pcs_glued`'s ghost words** (`CoreMode.vgK`), values of its body: the five words it loads
(`gluedVg`). The cells read through them are the semantic precondition's (`CFun.xpre`). -/
def vgLoops : List (FnId × List ℕ) := [(fn_idx% «lean_pcs_glued», gluedVg)]

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_glued
