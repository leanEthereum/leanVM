/-
  LeanVM.Guest.B1.Pcs.LevelTreeBridge

  A level's tree's placed statement, in the form its node takes, from the tree's own placed lemma.
-/

module

public import LeanVM.Guest.B1.Pcs.LevelAt
public import LeanVM.Guest.B1.Pcs.FinalAt
public import LeanVM.Guest.B1.Pcs.TreePlacedDefs
public import LeanVM.Guest.B1.Pcs.QueriesHonest

/-!
# The tree's placed lemma, as a level takes it

`pcs_tree`'s placed lemma (`TreePlacedW`) is stated on the words `pcs_queries` reads and writes of
the level's memory (`queriesLq`). A level's node lays out its query records region by region
(`LevelTreeKid`, `FinalTreeKid`): those regions hold `queriesLq`'s entries.

* `winsWords_level`: a position's windows' words are the level's.
* `queriesLq_sub`: `queriesLq`'s entries are among a layout that holds the tables, the windows'
  pointers, the marks, the folds and each query's windows.
* `levelTreeKid_of_placedW`, `finalTreeKid_of_placedW`: `LevelTreeKid` and `FinalTreeKid` from
  `TreePlacedW` at `queriesLq`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1 LeanVM.Guest.Memory
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Budget
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-- **A position's windows' words are the level's**: the windows below the cap, then the cap
leaf's index. -/
theorem winsWords_level {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) (q : ℕ) :
    winsWords (levelWindows n i) (levelCapDepth n i) q = levelWinsW n i q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hD, -⟩ := levelTables h16 h32 hi
  have hN : qwN (levelDepth n i) (levelCapDepth n i) = levelWindows n i + 1 := rfl
  rw [winsWords, levelWinsW, hN, Nat.add_comm (qw * levelWindows n i), hD]

/-- **`queriesLq`'s entries are among a layout that holds the level's query records**: the tables,
the queries' windows' pointers, their marks, their folds, and each query's windows behind its
pointer, the openings at the positions `pos`. -/
theorem queriesLq_sub {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n)
    {openings : List Opening} {alphas : List E} {pos : ℕ → ℕ}
    (hlen : openings.length = levelQueries n i)
    (hat : ∀ s < levelQueries n i, (openings.getD s default).leafIndex = pos s)
    {Lin : Layout} {sqE queriesE : ℕ} {winsE : ℕ → ℕ} (hsq : (sqE, expTabAllWords) ∈ Lin)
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

/-- **A level's tree's placed statement, as its node takes it**, from the tree's placed lemma on
the words `pcs_queries` reads and writes. -/
theorem levelTreeKid_of_placedW {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n)
    {H : LevelHonest} (hok : H.Ok n i)
    (h : ∀ (sqE queriesE : ℕ) (winsE : ℕ → ℕ),
      TreePlacedW cert n i H.openings H.alphas H.root (ptr queriesE) (ptr sqE * gen ^ winTabAt)
        (queriesLq i (levelWindows n i) (levelCapDepth n i) H.openings H.alphas sqE queriesE
          winsE)) :
    LevelTreeKid cert H n i := by
  intro Lin sqE queriesE ptE winsE hsq hal _ hwins hmarks hfolds hw
  exact h sqE queriesE winsE ptE Lin
    (queriesLq_sub (pos := H.pos (levelVars n i) (levelDepth n i)) h16 h32 hi hok.queries
      hok.at_pos hsq hwins hmarks hfolds hw) hal

/-- An opening of `2^n` words has two levels at least, at every size. -/
theorem levelCount_two_all :
    (List.range' 16 17).all (fun n ↦ decide (2 ≤ levelCount n)) = true := by decide +kernel

theorem levelCount_two {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) : 2 ≤ levelCount n :=
  of_decide_eq_true
    (List.all_eq_true.mp levelCount_two_all n (List.mem_range'_1.mpr ⟨h16, by omega⟩))

/-- **The final level's tree's placed statement, as its node takes it**, from the tree's placed
lemma on the words `pcs_queries` reads and writes. -/
theorem finalTreeKid_of_placedW {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {H : FinalHonest}
    (hok : H.Ok n)
    (h : ∀ (sqE queriesE : ℕ) (winsE : ℕ → ℕ),
      TreePlacedW cert n (levelCount n - 1) H.openings H.alphas H.root (ptr queriesE)
        (ptr sqE * gen ^ winTabAt)
        (queriesLq (levelCount n - 1) (levelWindows n (levelCount n - 1))
          (levelCapDepth n (levelCount n - 1)) H.openings H.alphas sqE queriesE winsE)) :
    FinalTreeKid cert H n := by
  have h2 := levelCount_two h16 h32
  have hi : levelCount n - 1 < levelCount n := by omega
  have hne : ¬levelCount n - 1 = 0 := by omega
  intro Lin sqE queriesE ptE winsE hsq hal _ hwins hmarks hfolds hw
  have ht := h sqE queriesE winsE ptE Lin
    (queriesLq_sub (pos := H.pos (levelDepth n (levelCount n - 1))) h16 h32 hi hok.queries
      hok.at_pos hsq hwins hmarks hfolds hw) hal
  rw [treeFn, ite_eq_right hne] at ht
  exact ht

end
end LeanVM.Guest.B1.Pcs
