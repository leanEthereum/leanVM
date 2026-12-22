/-
  LeanVM.Guest.CoreMode.Fn.pcs_path.Data

  `pcs_path`'s own routing data (`CoreMode/FnReg.lean`): its semantic contract, the cells of the record chain
  (`CoreMode/Fam/PcsRecDefs.lean`), with `shake_window`'s and `shake_part`'s, whose runs its record names.
-/

module

public import LeanVM.Guest.CoreMode.Fam.PcsRecDefs
public import LeanVM.Guest.B1.Pcs.PathT

namespace LeanVM.Guest.CoreMode.Own.pcs_path

open LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.B1.Pcs

@[expose] public section

/-- Its specialisations, each with its tie and its window count. -/
def rows : List (FnId × ℕ × ℕ) := pcsPathNames.zip pcsPathShapes

/-! The lists below named `…Held` are the registry's kinds `sems`, `semFns`, `vgLoops`, `glCallers` under other names:
`fnreg.py` reads a kind by its name, and these enter the registry together with their soundness (`Sound.lean`'s
`semFns_ok`), which rests on the level at `pcs_queries`' instances (`EndExec.PqPre`). -/

/-- **Its semantic contracts** (`FnReg.semOf`): each specialisation's (`pcsPathSem`), each `shake_window`'s of `QW`
levels and each `shake_part`'s of its part's levels (`shakeSem`). -/
def semsHeld : List (FnId × SemC) :=
  rows.map (fun p ↦ (p.1, pcsPathSem p.2.2)) ++ shakeWindowNames.map (·, shakeSem qw) ++
    shakePartNames.zipIdx.map fun p ↦ (p.1, shakeSem (partLevels p.2))

/-- The runs a specialisation may have exempt at entry: none under a tie `c < 3`; under the tie `3 + d`, the cells
it reads of its owner's record and run (`pcsXpre`). -/
def pathXpre (c w : ℕ) : CRun → Bool :=
  if c < 3 then fun _ ↦ false else pcsXpre (ppI w (c - 3)) (ppB (c - 3))

/-- **Their obligations are proved by hand** (`CoreMode.semB`): each specialisation with its owner's cells exempt at
entry, the shake functions with no run exempt. -/
def semFnsHeld : List (FnId × (CRun → Bool) × (CRun → Bool)) :=
  rows.map (fun p ↦ (p.1, pathXpre p.2.1 p.2.2, fun _ ↦ false)) ++
    (shakeWindowNames ++ shakePartNames).map (·, (fun _ ↦ false), fun _ ↦ false)

/-- **The merged paths' ghost words** (`CoreMode.vgK`), values of their bodies: the hinted owner, and the owner's
run of the window the paths part in, read from the owner's record. The cells read through them are the semantic
precondition's (`CFun.xpre`). -/
def vgLoopsHeld : List (FnId × List ℕ) :=
  (rows.filter (3 ≤ ·.2.1)).map fun p ↦ (p.1, [ppOwner (p.2.1 - 3), ppMergeY (p.2.1 - 3) p.2.2])

end

end LeanVM.Guest.CoreMode.Own.pcs_path
