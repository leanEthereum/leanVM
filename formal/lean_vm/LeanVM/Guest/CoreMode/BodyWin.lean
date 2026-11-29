/-
  LeanVM.Guest.CoreMode.BodyWin

  A long loop helper's checks of a window of its body, in one walk.
-/

module

public import LeanVM.Guest.CoreMode.RouteWin

/-!
# A window of a long body, one walk

A long loop helper's body windows each meet three checks over the same slice: the loop's (`winL`), the cells'
(`cellsB`) and the selectors' (`selGo`, `noRetTop`). `cellsWinL` walks the slice's statements once for the first two
(`stmtsAll_and`), and the selectors' check sits in the same kernel evaluation; `bodyWin_spec` gives each check back,
so the windows' chains (`LWins`, `BWins`, `SWins`) read them as before.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Guest.Core

@[expose] public section

/-- **`cellsB` and `winL` in one walk** of a slice's statements. -/
noncomputable def cellsWinL (j : ℕ) (Cf : CFun) (l : List Stmt) (ml : List (ℕ × ℕ)) : Bool :=
  stmtsAll (fun s ↦ (ptrCellB j s && retCellB j s) && (isBW s && winP Cf s)) l && l.all topOk &&
    decide (matchLens l = ml)

end

public section

/-- A walk of two predicates is the two walks. -/
theorem stmtsAll_and (p q : Stmt → Bool) (l : List Stmt) :
    stmtsAll (fun s ↦ p s && q s) l = (stmtsAll p l && stmtsAll q l) := by
  simp only [stmtsAll_eq]
  generalize Bridge.stmtsOf l = L
  induction L with
  | nil => rfl
  | cons s ss ih => simp only [List.all_cons, ih]; cases p s <;> cases q s <;> simp

/-- `cellsWinL` with the cells `c` (`valCell_cellJ`). -/
theorem cellsWinL_cell {j : ℕ} {c : V → ℕ} {D : FnV} (h : valCell (B2C.cellJ j) (FnV.of j) = valCell c D)
    (Cf : CFun) (l : List Stmt) (ml : List (ℕ × ℕ)) :
    cellsWinL j Cf l ml = (stmtsAll (fun s ↦ (ptrCellAt c D s && retCellAt c D s) && (isBW s && winP Cf s)) l &&
      l.all topOk && decide (matchLens l = ml)) := by
  rw [cellsWinL, ptrCellB, retCellB, ptrCellAt_congr h, retCellAt_congr h]

/-- `cellsB` with the cells `c` (`valCell_cellJ`). -/
theorem cellsB_cell {j : ℕ} {c : V → ℕ} {D : FnV} (h : valCell (B2C.cellJ j) (FnV.of j) = valCell c D)
    (l : List Stmt) : cellsB j l = (stmtsAll (fun s ↦ ptrCellAt c D s && retCellAt c D s) l && l.all topOk) := by
  rw [cellsB, ptrCellB, retCellB, ptrCellAt_congr h, retCellAt_congr h]

/-- **A body window's checks**, from its one evaluation: the selectors' `s`, the loop's and the cells'. -/
theorem bodyWin_spec {s : Bool} {j : ℕ} {Cf : CFun} {l : List Stmt} {ml : List (ℕ × ℕ)}
    (h : (s && cellsWinL j Cf l ml) = true) : s = true ∧ winL Cf l ml = true ∧ cellsB j l = true := by
  rw [cellsWinL, stmtsAll_and] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hs, ⟨⟨hc, hw⟩, ht⟩, hm⟩ := h
  refine ⟨hs, ?_, ?_⟩
  · rw [winL, hw, ht, hm]; rfl
  · rw [cellsB, hc, ht]; rfl

end

end LeanVM.Guest.CoreMode
