/-
  LeanVM.Guest.B1.LeanPcs.QueriesPlacedWords

  The exact words of `lean_pcs_queries`, within its words certificate's bound.
-/

module

public import LeanVM.Guest.Budget.LeanPcsLeafWords
public import LeanVM.Guest.B1.LeanPcs.PathT
public import LeanVM.Guest.B1.LeanPcs.Witness

/-!
# `lean_pcs_queries`' words

`lean_pcs_queries` is a leaf of the count: its placed lemma bounds its words before any memory exists,
by the exact count of its frames and its `links` buffer, a constant and a slope in the count of
queries. The kernel compares that count with the words certificate once (`queriesWords_ok`), as
`Budget/LeanPcsLeafWords.lean` does for the rounds' functions.

* `maxOver fs l`: the largest frame of the functions `l`;
* `pathTieW fs c w`: the words of `lean_pcs_path` at the tie `c` of `w` windows: its frame, a
  `shake_window` frame a whole window it hashes, a `shake_part` frame for a part, and
  `lean_pcs_same_digest`'s frame under a merge; `pathMaxW fs w`: the most over the ties;
* `queriesEntry fs i w`: the function's count: its frame, a record and the loop's last tail frame;
  and a query a record, the loop's frame, the leaf's and the most words of a path;
* **`queries_words_le`**: that count is within the bound of the leaf of the function's arm in
  `treeShp`.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest
open LeanVM.Guest.Budget LeanVM.Guest.Count

@[expose] public section

/-- The largest frame of the functions `l`. -/
def maxOver (fs : FnId → ℕ) (l : List FnId) : ℕ := l.foldl (fun m f ↦ Nat.max m (fs f)) 0

theorem foldl_max_ge {α : Type} (g : α → ℕ) : ∀ (l : List α) (m : ℕ),
    m ≤ l.foldl (fun m a ↦ Nat.max m (g a)) m
  | [], _ => le_rfl
  | a :: l, m => (Nat.le_max_left m (g a)).trans (foldl_max_ge g l _)

theorem le_foldl_max {α : Type} (g : α → ℕ) : ∀ (l : List α) (m : ℕ) {a : α}, a ∈ l →
    g a ≤ l.foldl (fun m a ↦ Nat.max m (g a)) m
  | b :: l, m, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact (Nat.le_max_right m (g a)).trans (foldl_max_ge g l _)
    · exact le_foldl_max g l _ h

/-- A function of the list has a frame at most the largest. -/
theorem le_maxOver (fs : FnId → ℕ) {l : List FnId} {f : FnId} (h : f ∈ l) :
    fs f ≤ maxOver fs l := le_foldl_max fs l 0 h

/-- **The words of `lean_pcs_path` at the tie `c` of `w` windows**: its frame; under a tie that reaches
the cap `w` windows' frames; none at the position of the path before; under a merge the whole
windows below the parting level, a part's frame when the level is inside a window, and
`lean_pcs_same_digest`'s. -/
def pathTieW (fs : FnId → ℕ) (c w : ℕ) : ℕ :=
  fs (leanPcsPathName c w) +
    (bif Nat.blt c 2 then w * maxOver fs shakeWindowNames
    else bif Nat.beq c 2 then 0
    else ppI w (c - 3) * maxOver fs shakeWindowNames +
      (bif Nat.beq (ppB (c - 3)) 0 then 0 else maxOver fs shakePartNames) +
      fs fn_idx% «lean_pcs_same_digest»)

/-- The most words of `lean_pcs_path` over the ties of `w` windows. -/
def pathMaxW (fs : FnId → ℕ) (w : ℕ) : ℕ :=
  (List.range (3 + qw * w)).foldl (fun m c ↦ Nat.max m (pathTieW fs c w)) 0

/-- A tie's path is within the most words of a path. -/
theorem pathTieW_le (fs : FnId → ℕ) {c w : ℕ} (hc : c < 3 + qw * w) :
    pathTieW fs c w ≤ pathMaxW fs w :=
  le_foldl_max (fun c ↦ pathTieW fs c w) _ 0 (List.mem_range.mpr hc)

/-- **`lean_pcs_queries`' exact words** at level `i` and `w` windows, over the frame sizes `fs`: from
one query on, its frame, the record before the first and the loop's last tail frame; and a query
its record, the loop's frame, the leaf's and the most words of a path. -/
noncomputable def queriesEntry (fs : FnId → ℕ) (i w : ℕ) : LeafWords :=
  ⟨queriesFn i w, some 5, 1,
    fs (queriesFn i w) + leanPcsRec + fs (tailKey (queriesLoopFn i w)),
    leanPcsRec + fs (queriesLoopFn i w) + fs (leafFn i) + pathMaxW fs w⟩

/-- The entries of the two levels' kinds at one to four windows are within their certificates'. -/
theorem queriesWords_ok :
    ((List.range 2).flatMap fun i ↦ (List.range' 1 4).map (queriesEntry fsFast i)).all
      (LeafWords.ok wcertFast) = true := by
  decide +kernel

/-- The arm of `lean_pcs_queries` in `treeShp` is the function. -/
theorem queriesArms_eq : ∀ w, 1 ≤ w → w ≤ 4 →
    leanPcsQueriesArms0.getD (w - 1) 0 = queriesFn 0 w ∧
      leanPcsQueriesArms.getD (w - 1) 0 = queriesFn 1 w := by
  decide +kernel

theorem queriesFn_small (i : ℕ) : ∃ i' < 2, (i' = 0 ↔ i = 0) ∧ leafFn i = leafFn i' ∧
    ∀ w, queriesFn i w = queriesFn i' w ∧ queriesLoopFn i w = queriesLoopFn i' w := by
  by_cases h : i = 0
  · exact ⟨0, by omega, by simp [h], by rw [h], fun w ↦ by rw [h]; exact ⟨rfl, rfl⟩⟩
  · exact ⟨1, by omega, by simp [h], by simp [leafFn, h],
      fun w ↦ by simp [queriesFn, queriesLoopFn, h]⟩

/-- The arm of `lean_pcs_queries` at level `i` and `w` windows in `treeShp` is the function. -/
theorem queriesArm_eq (i : ℕ) {w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) :
    (if i = 0 then leanPcsQueriesArms0 else leanPcsQueriesArms).getD (w - 1) 0 = queriesFn i w := by
  obtain ⟨a0, a1⟩ := queriesArms_eq w hw1 hw4
  by_cases h : i = 0
  · rw [ite_eq_left h, a0, h]
  · rw [ite_eq_right h, a1]
    simp [queriesFn, h]

/-- **`lean_pcs_queries`' exact words are within the bound of its leaf in the tree's shape**: for
`n ≥ 1` queries, its frame, the `LEAN_PCS_REC · (n + 1)` words of the links, and a query the loop's
frame, the leaf's and the most words of a path, then the loop's last tail frame. -/
theorem queries_words_le (i : ℕ) {w n : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) (h1 : 1 ≤ n)
    (hn : n < 2 ^ 64 - 1) :
    ∃ v, (armShp (if i = 0 then leanPcsQueriesArms0 else leanPcsQueriesArms) (w - 1) [(5, n)]).eval true
        wcertOf Deployed.fs = some v ∧
      Deployed.fs (queriesFn i w) + leanPcsRec * (n + 1) +
        (n * (Deployed.fs (queriesLoopFn i w) + (Deployed.fs (leafFn i) + pathMaxW Deployed.fs w)) +
          Deployed.fs (tailKey (queriesLoopFn i w))) ≤ v := by
  obtain ⟨i', hi', hi0, hlf, hfn⟩ := queriesFn_small i
  have hmem : queriesEntry fsFast i' w ∈
      (List.range 2).flatMap fun i ↦ (List.range' 1 4).map (queriesEntry fsFast i) :=
    List.mem_flatMap.mpr ⟨i', List.mem_range.mpr hi', List.mem_map.mpr
      ⟨w, by rw [List.mem_range'_1]; omega, rfl⟩⟩
  have hok := List.all_eq_true.mp queriesWords_ok _ hmem
  rw [fsFast_eq, wcertFast_eq] at hok
  obtain ⟨v, hv, hle⟩ := LeafWords.le hok true Deployed.fs (n := n) h1 hn
  have harm : armShp (if i = 0 then leanPcsQueriesArms0 else leanPcsQueriesArms) (w - 1) [(5, n)] =
      (queriesEntry Deployed.fs i' w).shp n := by
    obtain ⟨a0, a1⟩ := queriesArms_eq w hw1 hw4
    rw [armShp, LeafWords.shp, queriesEntry]
    by_cases h : i = 0
    · rw [ite_eq_left h, a0, hi0.mpr h]
    · have hi1 : i' = 1 := by
        have : i' ≠ 0 := fun h0 ↦ h (hi0.mp h0)
        omega
      rw [ite_eq_right h, a1, hi1]
  refine ⟨v, harm ▸ hv, le_trans (le_of_eq ?_) hle⟩
  rw [(hfn w).1, (hfn w).2, hlf, queriesEntry, Nat.mul_succ]
  ring

end
end LeanVM.Guest.B1.LeanPcs
