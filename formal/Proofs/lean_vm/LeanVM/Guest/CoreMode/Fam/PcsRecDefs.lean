/-
  LeanVM.Guest.CoreMode.Fam.PcsRecDefs

  The sets the semantic contracts of a leanPCS level's paths name: the cells of the record chain, a run's sibling
  cells, the queries' fold cells.
-/

module

public import LeanVM.Guest.CoreMode.Fam.OpenSemDefs
public import LeanVM.Guest.B1.Pcs.RecCells
public import LeanVM.Guest.B1.Pcs.ShakeT

/-!
# The leanPCS paths' contracts

`pcs_queries` walks a level's queries, a path each, and keeps a record a path in `links`
(`B1/Pcs/RecCells.lean`). A path tied below the cap (`pcs_merge`) reads the record of an earlier path, its owner:
the run pointer of the window they part in, and through it the sibling of the level they part at. Which windows an
earlier path hashed is its record's rest, a word of the memory, so no static signature says those cells are
written. Likewise a query's fold cell is written by the path that opens it, picked by a hinted slot.

* `shakeSem levels`: `shake_window` and `shake_part` guarantee each level's sibling's cells behind the run they
  return (cells their static contract promises too: a caller's obligations can cite a callee's semantic contract
  only);
* `pcsPathSem w`: `pcs_path` needs the cells of the records before its own (`ChainCells`) and guarantees its
  own record's (`RecCells`);
* `pqLoopSem w`: the loop of `pcs_queries` needs the cells of the records before the iteration's and guarantees
  the folds of the queries the iterations from it on open (`oqTop 1`, by their marks);
* `pqSem`: `pcs_queries` guarantees every query's fold, its run exempt at return (`pqXpost`);
* `pcsXpre i b`: a merged path's runs exempt at entry, over its ghost words, the hinted owner and the owner's run
  of window `i`: the owner's record's cell `i`, and the run's three cells of the sibling at bit `b`.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.B1 (qFold)
open LeanVM.Guest.B1.Pcs (pcsBlk pcsSib pcsRec RecCells ChainCells)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **`shake_window`'s and `shake_part`'s contract**, of `levels` levels, over `node` and the returned run pointer:
at return each level's hinted sibling, three cells from `PCS_BLK·r + PCS_SIB` behind the run. -/
def shakeSem (levels : ℕ) : SemC :=
  ⟨1, 1, fun _ _ _ ↦ False, fun _ ws y ↦ ∃ r < levels, ∃ j < 3,
    y = (ws.getD 1 0).limb 0 * addressOfIndex (pcsBlk * r + pcsSib + j), none⟩

/-- **`pcs_path`'s contract**, of `w` windows, over `leaf, rec, prev, links, xi, tabs, cap, flags` and its returned
word: at entry the cells of the records before the path's, at return its own record's. -/
def pcsPathSem (w : ℕ) : SemC :=
  ⟨8, 1, fun rd ws ↦ ChainCells w rd (ws.getD 3 0) (ws.getD 4 0), fun rd ws ↦ RecCells w rd (ws.getD 1 0), none⟩

/-- **The contract of `pcs_queries`' loop**, of `w` windows, over `xi, bound, links, queries, n_last, eqw, tabs, cap,
flags`: at entry the cells of the records before the iteration's path; at return the folds of the queries the
iterations from `xi` on open, those marked `g^k`, `e(xi) ≤ k < e(bound)`. -/
def pqLoopSem (w : ℕ) : SemC :=
  ⟨9, 0, fun rd ws ↦ ChainCells w rd (ws.getD 2 0) (ws.getD 0 0), oqTop 1, none⟩

/-- **`pcs_queries`' contract**, over `cap, flags, eqw, queries, tabs, n_g` and its returned word: at return the fold
of each of the level's `e(n_g)` queries. -/
def pqSem : SemC :=
  ⟨6, 1, fun _ _ _ ↦ False, fun _ ws y ↦ ∃ n < 2 ^ 32, ws.getD 5 0 = gen ^ n ∧ Folds (ws.getD 3 0) n y, none⟩

/-- `pcs_queries`' run exempt at return: every query's fold, `queries·g^(qFold + j)`, `j` below `n_g`'s exponent. -/
def pqXpost : CRun := ⟨⟨[(3, 1)], qFold⟩, 1, .num 0, .val 5⟩

/-- **A merged path's run exempt at entry**: one cell, over the ghost slots `8` (the hinted owner, `g^(its place)`)
and `9` (the owner's run of window `i`): cell `i` of the owner's record `links·owner^PCS_REC·g^PCS_REC` (`links` the
slot `3`), or one of the run's three cells from `PCS_BLK·b + PCS_SIB`. -/
def pcsXpre (i b : ℕ) (q : CRun) : Bool :=
  Nat.beq q.stride 1 && q.lo.eqK (.num 0) && q.hi.eqK (.num 1) &&
    ((basesEqK q.base.bases [(3, 1), (8, pcsRec)] && Nat.beq q.base.off (pcsRec + i)) ||
      (basesEqK q.base.bases [(9, 1)] && Nat.ble (pcsBlk * b + pcsSib) q.base.off &&
        Nat.ble q.base.off (pcsBlk * b + pcsSib + 2)))

end

end LeanVM.Guest.CoreMode
