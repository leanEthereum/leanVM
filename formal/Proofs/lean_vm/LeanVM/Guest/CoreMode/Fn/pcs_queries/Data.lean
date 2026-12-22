/-
  LeanVM.Guest.CoreMode.Fn.pcs_queries.Data

  `pcs_queries`' own routing data (`CoreMode/FnReg.lean`): its semantic contract, every query's fold, and its
  loop's, the cells of the record chain and the folds the iterations write (`CoreMode/Fam/PcsRecDefs.lean`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.PcsRecDefs
public import LeanVM.Guest.B1.Pcs.QueriesT

namespace LeanVM.Guest.CoreMode.Own.pcs_queries

open LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.B1.Pcs

@[expose] public section

/-- Its specialisations and their loops, each with its base and its window count. -/
def rows : List (FnId × FnId × ℕ × ℕ) := pqNames.zip (pqLoopNames.zip pqShapes)

/-! The lists below named `…Held` are the registry's kinds `sems`, `semFns`, `vgLoops`, `glCallers` under other names:
`fnreg.py` reads a kind by its name, and these enter the registry together with their soundness (`Sound.lean`'s
`semFns_ok`), which rests on the level at `pcs_queries`' instances (`EndExec.PqPre`). -/

/-- **Its semantic contracts** (`FnReg.semOf`): each specialisation's (`pqSem`), each loop's (`pqLoopSem`). -/
def semsHeld : List (FnId × SemC) :=
  rows.map (fun p ↦ (p.1, pqSem)) ++ rows.map fun p ↦ (p.2.1, pqLoopSem p.2.2.2)

/-- **Their obligations are proved by hand** (`CoreMode.semB`): each specialisation with its fold run exempt at
return (`pqXpost`), each loop with no run exempt. -/
def semFnsHeld : List (FnId × (CRun → Bool) × (CRun → Bool)) :=
  rows.map (fun p ↦ (p.1, (fun _ ↦ false), (· == pqXpost))) ++
    rows.map fun p ↦ (p.2.1, (fun _ ↦ false), fun _ ↦ false)

/-- **Its loops' callers and `pcs_path`'s** (`Res.callersM`): a specialisation enters its loop, and a loop iteration
calls a `pcs_path` of its window count, whatever its base. -/
def glCallersHeld : List (FnId × List FnId) :=
  (pqLoopNames.zip pqNames).map (fun p ↦ (p.1, [p.2])) ++
    (List.range 4).flatMap fun v ↦ (pqPathNames (v + 1)).map (·, [pqLoopName 0 (v + 1), pqLoopName 1 (v + 1)])

end

end LeanVM.Guest.CoreMode.Own.pcs_queries
