/-
  LeanVM.Guest.CoreMode.Fn.pcs_queries.Data

  `pcs_queries`' own routing data (`CoreMode/FnReg.lean`): its semantic contract, every query's
  fold, and its loop's, the cells of the record chain and the folds the iterations write
  (`CoreMode/Fam/PcsRecDefs.lean`); its caller `pcs_tree`'s, the windows' cells of the level's
  queries; the leaf's cells its loops' obligations cite; the exponent bound of the last query's word
  `n_last` in its loops.
-/

module

public import LeanVM.Guest.CoreMode.Fam.PcsRecDefs
public import LeanVM.Guest.B1.Pcs.QueriesT
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.pcs_queries__L_loop0

namespace LeanVM.Guest.CoreMode.Own.pcs_queries

open LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.B1.Pcs

@[expose] public section

/-- Its specialisations and their loops, each with its base and its window count. -/
def rows : List (FnId × FnId × ℕ × ℕ) := pqNames.zip (pqLoopNames.zip pqShapes)

/-- `pcs_tree`'s specialisations, the callers of `pcs_queries`. -/
def treeFns : List FnId := [fn_idx% «pcs_tree__L0_L5», fn_idx% «pcs_tree__L1_L6»]

/-- Its loops. -/
def loops : List FnId :=
  [fn_idx% «pcs_queries__L0_L1_loop0», fn_idx% «pcs_queries__L0_L2_loop0»,
      fn_idx% «pcs_queries__L0_L3_loop0»,
    fn_idx% «pcs_queries__L0_L4_loop0», fn_idx% «pcs_queries__L1_L1_loop0»,
        fn_idx% «pcs_queries__L1_L2_loop0»,
    fn_idx% «pcs_queries__L1_L3_loop0», fn_idx% «pcs_queries__L1_L4_loop0»]

/-- **Its exponent facts**: in each loop the last query's word `n_last` is `g^e`, `e < 512`, a level
having fewer than `512` queries. -/
def expFacts : List (FnId × ℕ × Option ℕ × ℕ) :=
  ((loops).map fun k ↦ (k, valf% «pcs_queries» «_loop0» "n_last", none, 512))

/-- **Its semantic contracts** (`FnReg.semOf`): each specialisation's (`pqSem`), each loop's
(`pqLoopSem`), and each `pcs_tree`'s (`pcsTreeSem`). -/
def sems : List (FnId × SemC) :=
  rows.map (fun p ↦ (p.1, pqSem p.2.2.2)) ++ rows.map (fun p ↦ (p.2.1, pqLoopSem p.2.2.2)) ++
    treeFns.map (·, pcsTreeSem)

/-- The three cells of the node a leaf's hash returns, in the leaf's slots: behind its returned
word. -/
def leafCells : List CCell := (List.range 3).map fun j ↦ ⟨[(2, 1)], j⟩

/-- **What its loops' obligations take as written by a callee** (`FnReg.semPostOf`): the cells of
the node the iteration's leaf returns, which its path reads behind the record's leaf pointer. -/
def semPosts : List
    (FnId × List (FnId × List CCell × List CRun × List (CCell × List ℕ) × List (CRun × List ℕ))) :=
  rows.map fun p ↦ (p.2.1, [(pqLeafName p.2.2.1, leafCells, [], [], [])])

/-- **Their obligations are proved by hand** (`CoreMode.semB`): each specialisation with its fold
run exempt at return (`pqXpost`), each loop with no run exempt, and each `pcs_tree` with none
either. -/
def semFns : List (FnId × (CRun → Bool) × (CRun → Bool)) :=
  rows.map (fun p ↦ (p.1, (fun _ ↦ false), (· == pqXpost))) ++
    rows.map (fun p ↦ (p.2.1, (fun _ ↦ false), fun _ ↦ false)) ++
    treeFns.map (·, (fun _ ↦ false), fun _ ↦ false)

/-- **Its loops' callers and `pcs_path`'s** (`Res.callersM`): a specialisation enters its loop, and
a loop iteration calls a `pcs_path` of its window count, whatever its base. -/
def glCallers : List (FnId × List FnId) :=
  (pqLoopNames.zip pqNames).map (fun p ↦ (p.1, [p.2])) ++
    (List.range 4).flatMap fun v ↦
        (pqPathNames (v + 1)).map (·, [pqLoopName 0 (v + 1), pqLoopName 1 (v + 1)])

end

end LeanVM.Guest.CoreMode.Own.pcs_queries
