/-
  LeanVM.Guest.CoreMode.Fam.PcsGluedDefs

  The cells `pcs_glued` reads at run-time counts, as the semantic contracts name them
  (`CoreMode.SemC`).
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.FoldDefs
public import LeanVM.Guest.B1.Pcs.Records

/-!
# What `pcs_glued` reads through a level's record

`pcs_glued(lv, ls, pts, pts1, acc)` reads, at counts its shape row holds: the level's query
positions and folds behind the pointer `lv[LV_QUERIES]`, its out-of-domain point behind
`lv[LV_OOD]`, and the closing point's coordinates after the level at `pts`, one plus them at `pts1`.
No static signature states these runs: their pointers and counts are loaded from records, and the
two loops of `pcs_open` walk the records. These sets are what the semantic contracts of the
functions that write the cells, of those that pass them on and of `pcs_glued` state.

* `ptrRun p n`: the cells `p·g^j`, `j < n`;
* `GluedCells rd lv ls`: the cells behind a level's record `lv`, at the counts of its shape row
  `ls`;
* `gluedEntry`: `pcs_glued`'s entry set; `gluedLoopPre`: `pcs_open_loop1`'s, the levels from its
  counter on; `gluedSem`, `gluedLoopSem`: the two contracts with these entry sets;
* `levelPost folds`: a level's return set, its record's cells and the `folds` challenges it writes;
  `levelLoopPost`: `pcs_open_loop0`'s, the levels from its counter on; `finalPost`: `pcs_final`'s,
  its challenges;
* the writers' return sets: `positionsPost per` (`level_positions`), `pointPost n`
  (`squeeze_point_from`, `pcs_closing`, `plus_one_run`), `foldRoundsPost` (`pcs_fold_rounds`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.B1.Pcs
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **The cells of a run**: `p·g^j`, `j < n`. -/
def ptrRun (p : E) (n : ℕ) (y : K) : Prop := ∃ j < n, y = p.limb 0 * addressOfIndex j

/-- **The cells behind a level's record** `lv`, at the counts of its shape row `ls`: the `n`
positions and the `n` folds of its queries behind `lv[LV_QUERIES]`, the `mu` words of its
out-of-domain point behind `lv[LV_OOD]`. -/
def GluedCells (rd : Reader) (lv ls : E) (y : K) : Prop :=
  ∃ q ood n mu, LoadHolds rd lv lvQueries q ∧ LoadHolds rd lv lvOod ood ∧
      LoadHolds rd ls lsQ (gen ^ n) ∧
    LoadHolds rd ls lsMu (gen ^ mu) ∧ n < 2 ^ 32 ∧ mu < 2 ^ 32 ∧
    ((ptrRun q n y ∨ Folds q n y) ∨ ptrRun ood mu y)

/-- **`pcs_glued`'s entry set**, at its parameters' words `lv, ls, pts, pts1, acc`: the level's
record's cells, and the `mu` coordinates at `pts` and at `pts1`. -/
def gluedEntry (rd : Reader) (ws : List E) (y : K) : Prop :=
  GluedCells rd (ws.getD 0 0) (ws.getD 1 0) y ∨
    ∃ mu < 2 ^ 32, LoadHolds rd (ws.getD 1 0) lsMu (gen ^ mu) ∧
      (ptrRun (ws.getD 2 0) mu y ∨ ptrRun (ws.getD 3 0) mu y)

/-- The words `pcs_open_loop1` calls `pcs_glued` at, at level `k`: the records at `chain` and
`levels`, the closing point at `pt`, one plus it at `pt1`. -/
def gluedWords (chain levels pt pt1 : E) (k : ℕ) : List E :=
  [chain * gen ^ (pcsLv * k), levels * gen ^ (pcsLs * k), pt * gen ^ (pcsFold0 + pcsFold * k),
    pt1 * gen ^ (pcsFold0 + pcsFold * k)]

/-- **`pcs_open_loop1`'s entry set**, at its parameters' words
`xl, last, chain, levels, pt, pt1, acc`: `pcs_glued`'s at each level from its counter to its bound.
-/
def gluedLoopPre (rd : Reader) (ws : List E) (y : K) : Prop :=
  ∃ l m k, ws.getD 0 0 = gen ^ l ∧ ws.getD 1 0 = gen ^ m ∧ m < 2 ^ 32 ∧ l ≤ k ∧ k < m ∧
    gluedEntry rd (gluedWords (ws.getD 2 0) (ws.getD 3 0) (ws.getD 4 0) (ws.getD 5 0) k) y

/-- **A level's return set**, at its parameters' words `lv, ls, pt, tabs`: its record's cells and
the `folds` challenges it writes at `pt`. -/
def levelPost (folds : ℕ) (rd : Reader) (ws : List E) (y : K) : Prop :=
  GluedCells rd (ws.getD 0 0) (ws.getD 1 0) y ∨ ptrRun (ws.getD 2 0) folds y

/-- **`pcs_open_loop0`'s return set**, at its parameters' words `xl, last, chain, levels, pt, tabs`:
a level's at each level from its counter to its bound, level `k`'s challenges at
`pt·g^(1 + PCS_FOLD·k)`. -/
def levelLoopPost (rd : Reader) (ws : List E) (y : K) : Prop :=
  ∃ l m k, ws.getD 0 0 = gen ^ l ∧ ws.getD 1 0 = gen ^ m ∧ m < 2 ^ 32 ∧ l ≤ k ∧ k < m ∧
    levelPost pcsFold rd [ws.getD 2 0 * gen ^ (pcsLv * k), ws.getD 3 0 * gen ^ (pcsLs * k),
      ws.getD 4 0 * gen ^ (1 + pcsFold * k)] y

/-- **`pcs_final`'s return set**, at its parameters' words `lv, ls, pt, tabs, yrsel`: the level's
challenges and the closing sumcheck's at `pt`, `PCS_FOLD` then one more than `yrsel`'s exponent. -/
def finalPost (_ : Reader) (ws : List E) (y : K) : Prop :=
  ∃ yr < 2 ^ 32, ws.getD 4 0 = gen ^ yr ∧ ptrRun (ws.getD 2 0) (pcsFold + (yr + 1)) y

/-- **`level_positions`' return set**, at its parameters' words
`word0, fs0, queries, tabs, squeezes_g`, `per` positions a squeeze: the positions' cells. -/
def positionsPost (per : ℕ) (_ : Reader) (ws : List E) (y : K) : Prop :=
  ∃ s < 2 ^ 32, ws.getD 4 0 = gen ^ s ∧ ptrRun (ws.getD 2 0) (per * s) y

/-- **The return set of a function that writes `n` words** at its parameter `slot`:
`squeeze_point_from` (slot `2`), `pcs_closing` (slot `3`), `plus_one_run` (slot `0`). -/
def pointPost (slot n : ℕ) (_ : Reader) (ws : List E) (y : K) : Prop := ptrRun (ws.getD slot 0) n y

/-- **`pcs_fold_rounds`' return set**, at its parameters' words
`fs0, cursor, claim, alphas, tabs, rounds_g`: the rounds' challenges at `alphas`. -/
def foldRoundsPost (_ : Reader) (ws : List E) (y : K) : Prop :=
  ∃ r < 2 ^ 32, ws.getD 5 0 = gen ^ r ∧ ptrRun (ws.getD 3 0) r y

/-- **`pcs_glued`'s contract**, over `lv, ls, pts, pts1, acc`: at entry the cells it reads at loaded
counts (`gluedEntry`). -/
def gluedSem : SemC := ⟨5, 0, gluedEntry, fun _ _ _ ↦ False, none⟩

/-- **`pcs_open_loop1`'s contract**, over `xl, last, chain, levels, pt, pt1, acc`: at entry
`pcs_glued`'s set at each level from its counter to its bound (`gluedLoopPre`). -/
def gluedLoopSem : SemC := ⟨7, 0, gluedLoopPre, fun _ _ _ ↦ False, none⟩

end

end LeanVM.Guest.CoreMode
