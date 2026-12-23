/-
  LeanVM.Guest.CoreMode.Fam.OpenSemDefs

  The sets the opening functions' semantic contracts name: the queries' fold cells by their marks,
  and a path run's window cells.
-/

module

public import LeanVM.Guest.CoreMode.Fam.FoldDefs
public import LeanVM.Guest.B1.Opening.Nodes
public import LeanVM.Guest.CoreMode.Core

/-!
# The opening functions' sets

A level's `n` paths each mark the query they open with a mark of their own, the loop's `k`-th path's
query marked `g^k`, `opening_first`'s `0` (`B1/Opening/Marks.lean`), and `links` holds each path's
run in position order. A fold cell written by a path is named here by its query's mark, read off the
final memory:

* `oqTop c rd ws`: at a loop iteration `x = g^i` of `N`, `c` paths an iteration, the fold cells of
  the queries marked `g^k`, `c·i ≤ k < c·N`: those the iterations from `i` on open;
* `oqFirstAt pd rd ws`: `opening_first`'s, the fold cell of the query marked `0`, and its run's
  windows;
* `RunWinCells pd rd link k`: the window cells of the run whose pointer is at `link·g^k`, not `0`.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.B1 (qMark qFold)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **A path run's windows**: the cells `w·g^(4·pd + 2 + o)`, `o ≤ pd / 6`, of the run whose pointer
`w ≠ 0` is at `link·g^k`. -/
def RunWinCells (pd : ℕ) (rd : Reader) (link : E) (k : ℕ) (y : K) : Prop :=
  ∃ w, w ≠ 0 ∧ LoadHolds rd link k w ∧ ∃ o ≤ pd / 6, y = w.limb 0 * addressOfIndex (4 * pd + 2 + o)

/-- **The folds the iterations from `x = g^i` on write**, `c` paths an iteration, at a loop's slot
words `ws` (`x, N, links, queries, n_last, …`): the fold cells of the queries marked `g^k`,
`c·i ≤ k < c·N`, `N = g^N`, `n_last = g^m`, the level's `m + 1` queries. -/
def oqTop (c : ℕ) (rd : Reader) (ws : List E) (y : K) : Prop :=
  ∃ m i N, m < 2 ^ 32 ∧ i < 2 ^ 32 ∧ N < 2 ^ 32 ∧ ws.getD 4 0 = gen ^ m ∧ ws.getD 0 0 = gen ^ i ∧
    ws.getD 1 0 = gen ^ N ∧ ∃ j < m + 1, ∃ k, c * i ≤ k ∧ k < c * N ∧
      LoadHolds rd (ws.getD 3 0) (qMark + j) (gen ^ k) ∧ y = foldAddr (ws.getD 3 0) j

/-- **`opening_first`'s folds and run**, at its slot words
(`cap, flags, coefs, queries, links, tabs, n_last, …`): the fold cell of the query marked `0`, and
the windows of the run at `links[1]`. -/
def oqFirstAt (pd : ℕ) (rd : Reader) (ws : List E) (y : K) : Prop :=
  (∃ m < 2 ^ 32, ws.getD 6 0 = gen ^ m ∧ ∃ j < m + 1, LoadHolds rd (ws.getD 3 0) (qMark + j) 0 ∧
    y = foldAddr (ws.getD 3 0) j) ∨
  RunWinCells pd rd (ws.getD 4 0) 1 y

/-! ## The contracts -/

/-- The paths an iteration of a loop of base `base` walks: two at level 0, one deeper. -/
def oqC (base : ℕ) : ℕ := if base = 1 then 2 else 1

@[simp] theorem oqC_zero : oqC 0 = 1 := rfl

@[simp] theorem oqC_one : oqC 1 = 2 := rfl

/-- **A loop's contract**, over its slots
`x, N, links, queries, n_last, zeros, coefs, tabs, cap, flags`: at entry the windows of the run
before, at `links·x^c`; at return the folds the iterations from `x` on open. -/
def oqLoopSem (base pd : ℕ) : SemC :=
  ⟨10, 0, fun rd ws ↦ RunWinCells pd rd (ws.getD 2 0 * ws.getD 0 0 ^ oqC base) 0,
      oqTop (oqC base), none⟩

/-- **`opening_first`'s contract**, over its slots
`cap, flags, coefs, queries, links, tabs, n_last, zeros`: at entry the windows of the run at
`links[0]`, none on a level's first path; at return `oqFirstAt`. -/
def oqFirstSem (pd : ℕ) :
    SemC := ⟨8, 0, fun rd ws ↦ RunWinCells pd rd (ws.getD 4 0) 0, oqFirstAt pd, none⟩

/-- **`level0_row`'s contract**, over `coefs, query` and its two returned words: its query's fold
cell at return. -/
def l0RowSem : SemC :=
    ⟨2, 2, fun _ _ _ ↦ False, fun _ ws y ↦ y = (ws.getD 1 0).limb 0 * addressOfIndex qFold, none⟩

/-- **`level0_rows`' contract**, over `coefs, query0, query1` and its four returned words: its
queries' fold cells at return. -/
def l0RowsSem : SemC :=
  ⟨3, 4, fun _ _ _ ↦ False, fun _ ws y ↦
    y = (ws.getD 1 0).limb 0 * addressOfIndex qFold ∨ y = (ws.getD 2 0).limb 0 *
        addressOfIndex qFold, none⟩

/-- **A run exempt at entry**: the one cell `prev·g^o` of the previous path's run at a window offset
`o` of a path of depth `pd`, `prev` the ghost slot `np` and the tie the next, while the tie's
exponent is at least `1`. -/
def oqXpre (np pd : ℕ) (q : CRun) : Bool :=
  Nat.beq q.stride 0 && q.lo.eqK (.num 0) && q.hi.eqK
      (.val (np + 1)) && basesEqK q.base.bases [(np, 1)] &&
    Nat.ble (4 * pd + 2) q.base.off && Nat.ble q.base.off (4 * pd + 2 + pd / 6)

end

end LeanVM.Guest.CoreMode
