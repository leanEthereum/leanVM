/-
  LeanVM.Guest.CoreMode.Fam.LeanPcsRecDefs

  The sets the semantic contracts of a leanPCS level's paths name: the cells of the record chain, a
  run's sibling cells, the queries' fold cells.
-/

module

public import LeanVM.Guest.CoreMode.Fam.OpenSemDefs
public import LeanVM.Guest.B1.LeanPcs.RecCells
public import LeanVM.Guest.B1.LeanPcs.ShakeT

/-!
# The leanPCS paths' contracts

`lean_pcs_queries` walks a level's queries, a path each, and keeps a record a path in `links`
(`B1/LeanPcs/RecCells.lean`). A path tied below the cap (`lean_pcs_merge`) reads the record of an earlier
path, its owner: the run pointer of the window they part in, and through it the sibling of the level
they part at. Which windows an earlier path hashed is its record's rest, a word of the memory, so no
static signature says those cells are written. Likewise a query's fold cell is written by the path
that opens it, picked by a hinted slot.

* `shakeSem levels`: `shake_window` and `shake_part` guarantee each level's sibling's cells behind
  the run they return (cells their static contract promises too: a caller's obligations can cite a
  callee's semantic contract only);
* `leanPcsPathSem w`: `lean_pcs_path` needs the cells of the records before its own (`ChainCells`) and the
  cells behind its record's pointers and theirs (`RecPtr`, `ChainPtr`), and guarantees its own
  record's (`RecCells`);
* `pqLoopSem w`: the loop of `lean_pcs_queries` needs the cells of the records before the iteration's,
  the windows' cells of the level's queries and the cells behind those records' pointers, and
  guarantees the folds of the queries the iterations from it on open (`oqTop 1`, by their marks);
* `pqSem w`: `lean_pcs_queries` needs the windows' cells of the level's queries and guarantees every
  query's fold, its run exempt at return (`pqXpost`);
* `QWin`, `RecPtr`, `ChainPtr`: the cells behind the queries' windows pointers and behind a record's
  windows and leaf pointers, which a level writes before its tree and a leaf's hash before its path:
  no static signature states them at a run-time count;
* `leanPcsTreeSem`: `lean_pcs_tree` needs the windows' cells of the level's queries;
* `leanPcsXpre i b`: a merged path's runs exempt at entry, over its ghost words, the hinted owner and
  the owner's run of window `i`: the owner's record's cell `i`, and the run's three cells of the
  sibling at bit `b`;
* `ptrXpre s lo hi`: a path's run exempt at entry behind a pointer it loads from a record, the ghost
  word of slot `s`: one cell at an offset from `lo` to `hi`.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core
open LeanVM.Guest.B1 (qFold qWins)
open LeanVM.Guest.B1.LeanPcs (leanPcsBlk leanPcsSib leanPcsRec RecCells RecChain ChainCells recWins recLeaf)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **The windows' cells of a level's queries**: the cells `0 .. w` behind the windows pointer of
each of the first `n` queries at `queries`, a path's `w` windows and its cap leaf's index. -/
def QWin (w : ℕ) (rd : Reader) (queries : E) (n : ℕ) (y : K) : Prop :=
  ∃ j < n, ∃ p, LoadHolds rd queries (qWins + j) p ∧ ∃ i ≤ w, y = p.limb 0 * addressOfIndex i

/-- **The cells behind a record's two pointers**: its windows' cells `0 .. w`, and the three cells
of its leaf's node. -/
def RecPtr (w : ℕ) (rd : Reader) (rec : E) (y : K) : Prop :=
  (∃ p, LoadHolds rd rec recWins p ∧ ∃ i ≤ w, y = p.limb 0 * addressOfIndex i) ∨
    ∃ p, LoadHolds rd rec recLeaf p ∧ ∃ i < 3, y = p.limb 0 * addressOfIndex i

/-- **The cells behind the pointers of the records before the path of counter `xi`**: `xi = g^n`,
the records of the paths `k < n` in `links` (`RecPtr`). -/
abbrev ChainPtr (w : ℕ) (rd : Reader) : E → E → K → Prop := RecChain (RecPtr w rd)

/-- **`shake_window`'s and `shake_part`'s contract**, of `levels` levels, over `node` and the
returned run pointer: at return each level's hinted sibling, three cells from `LEAN_PCS_BLK·r + LEAN_PCS_SIB`
behind the run. -/
def shakeSem (levels : ℕ) : SemC :=
  ⟨1, 1, fun _ _ _ ↦ False, fun _ ws y ↦ ∃ r < levels, ∃ j < 3,
    y = (ws.getD 1 0).limb 0 * addressOfIndex (leanPcsBlk * r + leanPcsSib + j)⟩

/-- **`lean_pcs_path`'s contract**, of `w` windows, over `leaf, rec, prev, links, xi, tabs, cap, flags`
and its returned word: at entry the cells of the records before the path's (`ChainCells`), the cells
behind its own record's pointers (`RecPtr`) and behind those of the records before it (`ChainPtr`);
at return its own record's cells. -/
def leanPcsPathSem (w : ℕ) : SemC :=
  ⟨8, 1, fun rd ws y ↦ ChainCells w rd (ws.getD 3 0) (ws.getD 4 0) y ∨ RecPtr w rd (ws.getD 1 0) y ∨
      ChainPtr w rd (ws.getD 3 0) (ws.getD 4 0) y,
    fun rd ws ↦ RecCells w rd (ws.getD 1 0)⟩

/-- **The contract of `lean_pcs_queries`' loop**, of `w` windows, over
`xi, bound, links, queries, n_last, eqw, tabs, cap, flags`: at entry the cells of the records before
the iteration's path (`ChainCells`), the windows' cells of the level's queries, `bound = g^n` of
them (`QWin`), and the cells behind the pointers of the records before the iteration's (`ChainPtr`);
at return the folds of the queries the iterations from `xi` on open, those marked `g^k`,
`e(xi) ≤ k < e(bound)`. -/
def pqLoopSem (w : ℕ) : SemC :=
  ⟨9, 0, fun rd ws y ↦ ChainCells w rd (ws.getD 2 0) (ws.getD 0 0) y ∨
      (∃ n, n < 2 ^ 32 ∧ ws.getD 1 0 = gen ^ n ∧ QWin w rd (ws.getD 3 0) n y) ∨
      ChainPtr w rd (ws.getD 2 0) (ws.getD 0 0) y,
    oqTop 1⟩

/-- **`lean_pcs_queries`' contract**, of `w` windows, over `cap, flags, eqw, queries, tabs, n_g` and its
returned word: at entry the windows' cells of the level's queries, `n_g = g^n` of them (`QWin`); at
return the fold of each. -/
def pqSem (w : ℕ) : SemC :=
  ⟨6, 1, fun rd ws y ↦ ∃ n, n < 2 ^ 32 ∧ ws.getD 5 0 = gen ^ n ∧ QWin w rd (ws.getD 3 0) n y,
    fun _ ws y ↦ ∃ n < 2 ^ 32, ws.getD 5 0 = gen ^ n ∧ Folds (ws.getD 3 0) n y⟩

/-- **`lean_pcs_tree`'s contract**, over `queries, alphas, tabs, n_g, capsel, wsel` and its three
returned words: at entry, for `wsel = g^(w - 1)` and `n_g = g^n`, the windows' cells of the level's
`n` queries (`QWin`), which the `lean_pcs_queries` of `w` windows it dispatches reads. Nothing at return:
its callers cite its static contract's folds. -/
def leanPcsTreeSem : SemC :=
  ⟨6, 3, fun rd ws y ↦ ∃ w n, 1 ≤ w ∧ w ≤ 4 ∧ n < 2 ^ 32 ∧ ws.getD 5 0 = gen ^ (w - 1) ∧
      ws.getD 3 0 = gen ^ n ∧
    QWin w rd (ws.getD 0 0) n y, fun _ _ _ ↦ False⟩

/-- `lean_pcs_queries`' run exempt at return: every query's fold, `queries·g^(qFold + j)`, `j` below
`n_g`'s exponent. -/
def pqXpost : CRun := ⟨⟨[(3, 1)], qFold⟩, 1, .num 0, .val 5⟩

/-- **A merged path's run exempt at entry**: one cell, over the ghost slots `8` (the hinted owner,
`g^(its place)`) and `9` (the owner's run of window `i`): cell `i` of the owner's record
`links·owner^LEAN_PCS_REC·g^LEAN_PCS_REC` (`links` the slot `3`), or one of the run's three cells from
`LEAN_PCS_BLK·b + LEAN_PCS_SIB`. -/
def leanPcsXpre (i b : ℕ) (q : CRun) : Bool :=
  Nat.beq q.stride 1 && q.lo.eqK (.num 0) && q.hi.eqK (.num 1) &&
    ((basesEqK q.base.bases [(3, 1), (8, leanPcsRec)] && Nat.beq q.base.off (leanPcsRec + i)) ||
      (basesEqK q.base.bases [(9, 1)] && Nat.ble (leanPcsBlk * b + leanPcsSib) q.base.off &&
        Nat.ble q.base.off (leanPcsBlk * b + leanPcsSib + 2)))

/-- **A path's run exempt at entry behind a pointer**: one cell, at an offset from `lo` to `hi` past
the ghost word of slot `s`, a pointer the path loads from a record. -/
def ptrXpre (s lo hi : ℕ) (q : CRun) : Bool :=
  Nat.beq q.stride 1 && q.lo.eqK (.num 0) && q.hi.eqK (.num 1) && basesEqK q.base.bases [(s, 1)] &&
    Nat.ble lo q.base.off && Nat.ble q.base.off hi

end

end LeanVM.Guest.CoreMode
