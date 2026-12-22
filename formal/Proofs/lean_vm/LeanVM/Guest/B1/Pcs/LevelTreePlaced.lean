/-
  LeanVM.Guest.B1.Pcs.LevelTreePlaced

  A level's tree's placed statement, as its node takes it, from `pcs_path`'s placed lemma.
-/

module

public import LeanVM.Guest.B1.Pcs.LevelTreeBridge
public import LeanVM.Guest.B1.Pcs.TreePlaced
public import LeanVM.Guest.B1.Pcs.QueriesPlacedW
public import LeanVM.Guest.B1.Pcs.QueriesPlacedAll

/-!
# A level's tree, placed, from its paths

`pcs_tree`'s placed lemma (`pcs_tree_placedW`) takes `pcs_queries`' (`queriesPlacedW`), which
takes `pcs_path`'s at the honest walk (`PathPlacedHyp`). So a level's node has its tree's placed
statement from the paths' lemma, the phase's rows and its walk to the root.

* `levelTreeKid_of_path`: `LevelTreeKid H n i`, a level before the final one;
* `finalTreeKid_of_path`: `FinalTreeKid H n`, the final level;
* `levelTreeKid`, `finalTreeKid`: the same with the paths' lemma discharged
  (`queriesPlacedAll`): from the phase's rows, its walk to the root and a bound of the tree's
  shape alone.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanPcs

@[expose] public section

/-- **A level's tree's placed statement, from its paths'**: at level `i` of `2^n` words, a level
before the final one, on the accepted level `H` whose openings' rows have the level's width and
whose openings sorted by position are a walk to its root, given `pcs_path`'s placed lemma at the
honest walk within the most words of a path, and a bound of the tree's shape. -/
theorem levelTreeKid_of_path {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n)
    {H : LevelHonest} (hok : H.Ok n i)
    (hrows : ∀ o ∈ H.openings, o.leaf.length = rowLen (levelBase i) (levelFolds i))
    (hwalk : Walk treeHash H.root (levelDepth n i)
      ((Prover.pcsOpenedQueries H.openings).map (·.1)))
    {Bp : ℕ → ℕ}
    (hpath : PathPlacedHyp
      (lvlOf i (levelWindows n i) (levelCapDepth n i) H.openings H.alphas) Bp)
    (hBp : ∀ k, Bp k ≤ pathMaxW LeanVM.Guest.B2C.fs (levelWindows n i)) {v : ℕ}
    (hev : (treeShp n i).eval true wcertOf LeanVM.Guest.B2C.fs = some v) :
    LevelTreeKid H n i := by
  have hal : H.alphas.length = levelFold i := (length_foldRun hok.run).trans hok.rounds
  have hne : H.openings ≠ [] := fun h ↦ by
    have h0 := levelQueries_pos h16 h32 hi
    rw [← hok.queries, h] at h0
    exact absurd h0 (by simp)
  exact levelTreeKid_of_placedW h16 h32 hi hok fun sqE queriesE winsE ↦
    pcs_tree_placedW h16 h32 hi hne hwalk hal
      (queriesPlacedW h16 h32 hi hok.queries hal hrows hwalk hpath hBp sqE queriesE winsE) hev

/-- **The final level's tree's placed statement, from its paths'**: for `2^n` words, on the
accepted level `H` whose openings' rows have the level's width and whose openings sorted by
position are a walk to its root, given `pcs_path`'s placed lemma at the honest walk within the
most words of a path, and a bound of the tree's shape. -/
theorem finalTreeKid_of_path {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {H : FinalHonest}
    (hok : H.Ok n)
    (hrows : ∀ o ∈ H.openings,
      o.leaf.length = rowLen (levelBase (levelCount n - 1)) (levelFolds (levelCount n - 1)))
    (hwalk : Walk treeHash H.root (levelDepth n (levelCount n - 1))
      ((Prover.pcsOpenedQueries H.openings).map (·.1)))
    {Bp : ℕ → ℕ}
    (hpath : PathPlacedHyp
      (lvlOf (levelCount n - 1) (levelWindows n (levelCount n - 1))
        (levelCapDepth n (levelCount n - 1)) H.openings H.alphas) Bp)
    (hBp : ∀ k, Bp k ≤ pathMaxW LeanVM.Guest.B2C.fs (levelWindows n (levelCount n - 1))) {v : ℕ}
    (hev : (treeShp n (levelCount n - 1)).eval true wcertOf LeanVM.Guest.B2C.fs = some v) :
    FinalTreeKid H n := by
  have h2 := levelCount_two h16 h32
  have hi : levelCount n - 1 < levelCount n := by omega
  have hne0 : ¬levelCount n - 1 = 0 := by omega
  have hf : levelFold (levelCount n - 1) = pcsFold := by
    rw [constTables.2.2.2.2.2.1]
    simp [levelFold, hne0]
  have hal : H.alphas.length = levelFold (levelCount n - 1) :=
    ((length_foldRun hok.run).trans hok.rounds).trans hf.symm
  have hne : H.openings ≠ [] := fun h ↦ by
    have h0 := levelQueries_pos h16 h32 hi
    rw [← hok.queries, h] at h0
    exact absurd h0 (by simp)
  exact finalTreeKid_of_placedW h16 h32 hok fun sqE queriesE winsE ↦
    pcs_tree_placedW h16 h32 hi hne hwalk hal
      (queriesPlacedW h16 h32 hi hok.queries hal hrows hwalk hpath hBp sqE queriesE winsE) hev

/-- **A level's tree's placed statement**: at level `i` of `2^n` words, on the accepted level `H`
whose openings' rows have the level's width and whose openings sorted by position are a walk to
its root, given a bound of the tree's shape. -/
theorem levelTreeKid {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n)
    {H : LevelHonest} (hok : H.Ok n i)
    (hrows : ∀ o ∈ H.openings, o.leaf.length = rowLen (levelBase i) (levelFolds i))
    (hwalk : Walk treeHash H.root (levelDepth n i)
      ((Prover.pcsOpenedQueries H.openings).map (·.1))) {v : ℕ}
    (hev : (treeShp n i).eval true wcertOf LeanVM.Guest.B2C.fs = some v) :
    LevelTreeKid H n i := by
  have hal : H.alphas.length = levelFold i := (length_foldRun hok.run).trans hok.rounds
  have hne : H.openings ≠ [] := fun h ↦ by
    have h0 := levelQueries_pos h16 h32 hi
    rw [← hok.queries, h] at h0
    exact absurd h0 (by simp)
  exact levelTreeKid_of_placedW h16 h32 hi hok fun sqE queriesE winsE ↦
    pcs_tree_placedW h16 h32 hi hne hwalk hal
      (queriesPlacedAll h16 h32 hi hok.queries hal hrows hwalk sqE queriesE winsE) hev

/-- **The final level's tree's placed statement**: for `2^n` words, on the accepted level `H`
whose openings' rows have the level's width and whose openings sorted by position are a walk to
its root, given a bound of the tree's shape. -/
theorem finalTreeKid {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {H : FinalHonest} (hok : H.Ok n)
    (hrows : ∀ o ∈ H.openings,
      o.leaf.length = rowLen (levelBase (levelCount n - 1)) (levelFolds (levelCount n - 1)))
    (hwalk : Walk treeHash H.root (levelDepth n (levelCount n - 1))
      ((Prover.pcsOpenedQueries H.openings).map (·.1))) {v : ℕ}
    (hev : (treeShp n (levelCount n - 1)).eval true wcertOf LeanVM.Guest.B2C.fs = some v) :
    FinalTreeKid H n := by
  have h2 := levelCount_two h16 h32
  have hi : levelCount n - 1 < levelCount n := by omega
  have hne0 : ¬levelCount n - 1 = 0 := by omega
  have hf : levelFold (levelCount n - 1) = pcsFold := by
    rw [constTables.2.2.2.2.2.1]
    simp [levelFold, hne0]
  have hal : H.alphas.length = levelFold (levelCount n - 1) :=
    ((length_foldRun hok.run).trans hok.rounds).trans hf.symm
  have hne : H.openings ≠ [] := fun h ↦ by
    have h0 := levelQueries_pos h16 h32 hi
    rw [← hok.queries, h] at h0
    exact absurd h0 (by simp)
  exact finalTreeKid_of_placedW h16 h32 hok fun sqE queriesE winsE ↦
    pcs_tree_placedW h16 h32 hi hne hwalk hal
      (queriesPlacedAll h16 h32 hi hok.queries hal hrows hwalk sqE queriesE winsE) hev

end
end LeanVM.Guest.B1.Pcs
