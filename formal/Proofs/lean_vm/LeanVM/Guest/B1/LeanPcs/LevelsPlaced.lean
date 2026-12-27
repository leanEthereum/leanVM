/-
  LeanVM.Guest.B1.LeanPcs.LevelsPlaced

  `lean_pcs_level` and `lean_pcs_final` are complete, placed, on an accepted level: their tree's placed
  statement, from `lean_pcs_path`'s placed lemma.
-/

module

public import LeanVM.Guest.B1.LeanPcs.LevelPlaced
public import LeanVM.Guest.B1.LeanPcs.FinalPlaced
public import LeanVM.Guest.B1.LeanPcs.TreePlaced
public import LeanVM.Guest.B1.LeanPcs.QueriesPlacedW
public import LeanVM.Guest.B1.LeanPcs.QueriesPlacedAll
public import LeanVM.Guest.B1.VerifySub.DeployedRuns

/-!
# `lean_pcs_level` and `lean_pcs_final`, placed, from the accepted level alone

`lean_pcs_level_placed_of_tree` and `lean_pcs_final_placed_of_tree` take their tree's placed statement (`LevelTreeKid`). `lean_pcs_tree`'s placed lemma (`lean_pcs_tree_placedW`) takes `lean_pcs_queries`' (`queriesPlacedAll`), stated on the words `lean_pcs_queries` reads and writes of the level's memory (`queriesLq`), which a level's node lays out region by region.

* `winsWords_level`: a position's windows' words are the level's.
* `queriesLq_sub`: `queriesLq`'s entries are among a layout that holds the tables, the windows' pointers, the marks, the folds and each query's windows.
* `levelTreeKid`: `LevelTreeKid`, at any level, from the openings' count, positions, rows and walk to the root.
* **`lean_pcs_level_placed`**, **`lean_pcs_final_placed`**: `LeanPcsLevelPlaced H n i` and `LeanPcsFinalPlaced H n` on an accepted level, within the words of its shape.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1 LeanVM.Guest.Memory
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open _root_.LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-! ## The tree -/

/-- **A position's windows' words are the level's**: the windows below the cap, then the cap
leaf's index. -/
theorem winsWords_level {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) (q : ℕ) :
    winsWords (levelWindows n i) (levelCapDepth n i) q = levelWinsW n i q := by
  have hD := (levelTables h16 h32 hi).depth_eq
  have hN : qwN (levelDepth n i) (levelCapDepth n i) = levelWindows n i + 1 := rfl
  rw [winsWords, levelWinsW, hN, Nat.add_comm (qw * levelWindows n i), hD]

/-- **`queriesLq`'s entries are among a layout that holds the level's query records**: the tables,
the queries' windows' pointers, their marks, their folds, and each query's windows behind its
pointer, the openings at the positions `pos`. -/
theorem queriesLq_sub {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n)
    {openings : List Opening} {alphas : List E} {pos : ℕ → ℕ}
    (hlen : openings.length = levelQueries n i)
    (hat : ∀ s < levelQueries n i, (openings.getD s default).leafIndex = pos s) {Lin : Layout}
    {sqE queriesE : ℕ} {winsE : ℕ → ℕ} (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hwins : (queriesE + qWins, (List.range (levelQueries n i)).map fun s ↦ ptr (winsE s)) ∈ Lin)
    (hmarks : (queriesE + qMark,
      (List.range openings.length).map fun s ↦ gen ^ placeOf openings s) ∈ Lin)
    (hfolds : (queriesE + qFold,
      openings.map fun o ↦ foldRow (lanesOf (levelBase i) o.leaf) alphas) ∈ Lin)
    (hw : ∀ s < levelQueries n i, (winsE s, levelWinsW n i (pos s)) ∈ Lin) :
    ∀ e ∈ queriesLq i (levelWindows n i) (levelCapDepth n i) openings alphas sqE queriesE winsE,
      e ∈ Lin := by
  intro e he
  simp only [queriesLq, List.cons_append, List.nil_append, List.mem_cons, List.mem_map,
    List.mem_range] at he
  rcases he with rfl | rfl | rfl | rfl | ⟨s, hs, rfl⟩
  · exact hsq
  · rw [hlen]; exact hwins
  · exact hmarks
  · exact hfolds
  · rw [hlen] at hs
    rw [hat s hs, winsWords_level h16 h32 hi]
    exact hw s hs

/-- **A level's tree's placed statement**, at level `i` of `2^n` words, final or not: its
openings are its queries', at the positions `pos`, their rows of the level's width, and sorted by
position a walk to its root, given a bound of the tree's shape. -/
theorem levelTreeKid (hR : B1.VerifySub.DeployedRuns cert) {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32)
    (hi : i < levelCount n) {openings : List Opening} {alphas : List E} {root : Digest320}
    {pos : ℕ → ℕ} (hq : openings.length = levelQueries n i)
    (hat : ∀ s < levelQueries n i, (openings.getD s default).leafIndex = pos s)
    (hal : alphas.length = levelFold i)
    (hrows : ∀ o ∈ openings, o.leaf.length = rowLen (levelBase i) (levelFolds i))
    (hwalk : Walk treeHash root (levelDepth n i) ((Prover.leanPcsOpenedQueries openings).map (·.1)))
    {v : ℕ} (hev : (treeShp n i).eval true wcertOf LeanVM.Guest.Deployed.fs = some v) :
    LevelTreeKid cert n i openings alphas root pos := by
  have hne : openings ≠ [] := fun h ↦ by
    have h0 := levelQueries_pos h16 h32 hi
    rw [← hq, h] at h0
    exact absurd h0 (by simp)
  intro Lin sqE queriesE ptE winsE hsq hpt hwins hmarks hfolds hw
  exact lean_pcs_tree_placedW h16 h32 hi hne hwalk hal
    (queriesPlacedAll hR h16 h32 hi hq hal hrows hwalk sqE queriesE winsE) hev ptE Lin
    (queriesLq_sub h16 h32 hi hq hat hsq hwins hmarks hfolds hw) hpt

/-! ## The levels -/

/-- **`lean_pcs_level` is complete, placed**, at level `i` of `2^n` words, a level before the final
one, on the accepted level `H`, within the words of the level's shape. -/
theorem lean_pcs_level_placed (hR : B1.VerifySub.DeployedRuns cert) {n i : ℕ} (h16 : 16 ≤ n)
    (h32 : n ≤ 32) (hi : i + 1 < levelCount n) {H : LevelHonest} (hok : H.Ok n i) {v : ℕ}
    (hv : (levelShp n i).eval true wcertOf LeanVM.Guest.Deployed.fs = some v) :
    LeanPcsLevelPlaced cert H n i := by
  obtain ⟨vs, -, hvk, -⟩ := levelShp_eval hv
  exact lean_pcs_level_placed_of_tree hR h16 h32 hi hok
    (levelTreeKid hR h16 h32 (by omega) hok.queries hok.at_pos
      ((length_foldRun hok.run).trans hok.rounds) hok.rows hok.walk (hvk 4 (by omega))) hv

/-- **`lean_pcs_final` is complete, placed**, for `2^n` words on the accepted final level `H`, where
`v` is the words of `finalShp`. -/
theorem lean_pcs_final_placed (hR : B1.VerifySub.DeployedRuns cert) {n : ℕ} (h16 : 16 ≤ n)
    (h32 : n ≤ 32) {H : FinalHonest} (hok : H.Ok n) {v : ℕ}
    (hv : (finalShp n (levelCount n - 1)).eval true wcertOf LeanVM.Guest.Deployed.fs = some v) :
    LeanPcsFinalPlaced cert H n := by
  obtain ⟨vs, -, hvk, -⟩ := finalShp_eval hv
  have h2 := (levelCount_bounds h16 h32).1
  exact lean_pcs_final_placed_of_tree hR h16 h32 hok
    (levelTreeKid hR h16 h32 (by omega) hok.queries hok.at_pos
      (((length_foldRun hok.run).trans hok.rounds).trans (levelFold_last h16 h32).symm) hok.rows
      hok.walk (hvk 3 (by omega))) hv

end
end LeanVM.Guest.B1.LeanPcs
