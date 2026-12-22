module

public import LeanVM.Guest.DecodeR.Cells

/-!
# The decoder compiled: the sites' packed cells are small

Every number of every site's table (`cellTabs`) is a word of four cells below `2^14`
(`cellTabs_small`), one kernel check a table, apart from the links' kit so that an edit there does
not check them again.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Guest.DecodeR

@[expose] public section

/-- A site's packed cells: words, each of four cells below `2^14`. -/
def Small (a : Array ℕ) : Prop :=
  ∀ i, a.getD i 0 < 2 ^ 64 ∧ ∀ j < 4, (a.getD i 0 >>> (16 * j)) % 2 ^ 16 < 2 ^ 14

/-- The check of a packed number (`Small`'s). -/
def smallCells (x : ℕ) : Bool :=
  decide (x < 2 ^ 64) && (List.range 4).all fun j ↦ decide ((x >>> (16 * j)) % 2 ^ 16 < 2 ^ 14)

theorem small_of_all {l : List ℕ} (h : l.all smallCells = true) : Small l.toArray := by
  have h0 : smallCells 0 = true := by native_decide
  intro i
  have hx : smallCells (l.toArray.getD i 0) = true := by
    unfold Array.getD
    split
    · rename_i hi
      exact List.all_eq_true.1 h _ (List.getElem_mem (by simpa using hi))
    · exact h0
  simp only [smallCells, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    at hx
  exact ⟨hx.1, hx.2⟩

/-- **The sites' packed cells are below `2^64`**, every table's. -/
structure TabsSmall (T : CellTabs) : Prop where
  main : Small T.main
  xmssFrame : Small T.xmssFrame
  sphincsFrame : Small T.sphincsFrame
  layerFrame : Small T.layerFrame
  daWords : Small T.daWords
  aggWords : Small T.aggWords
  verifySubWords : Small T.verifySubWords
  osWord9 : Small T.osWord9
  osCallWords : Small T.osCallWords
  lqWords : Small T.lqWords
  oqFnOdd : Small T.oqFnOdd
  oqFnSibs : Small T.oqFnSibs
  oqFnArgs : Small T.oqFnArgs
  oqLoopL0 : Small T.oqLoopL0
  oqLoopHeads : Small T.oqLoopHeads
  oqLoopRows : Small T.oqLoopRows
  oqLoopSibs : Small T.oqLoopSibs
  l0Row : Small T.l0Row
  l0Rows : Small T.l0Rows
  oqFnFirst : Small T.oqFnFirst

theorem cellTabs_small : TabsSmall cellTabs where
  main := small_of_all (l := Guest.Sites.mainRowCells) (by native_decide)
  xmssFrame := small_of_all (l := Guest.Sites.xmssFrameCells) (by native_decide)
  sphincsFrame := small_of_all (l := Guest.Sites.sphincsFrameCells) (by native_decide)
  layerFrame := small_of_all (l := Guest.Sites.layerFrameCells) (by native_decide)
  daWords := small_of_all (l := Guest.Sites.daWordsCells) (by native_decide)
  aggWords := small_of_all (l := Guest.Sites.aggWordsCells) (by native_decide)
  verifySubWords := small_of_all (l := Guest.Sites.verifySubWordsCells) (by native_decide)
  osWord9 := small_of_all (l := Guest.Sites.osWord9Cells) (by native_decide)
  osCallWords := small_of_all (l := Guest.Sites.osCallWordsCells) (by native_decide)
  lqWords := small_of_all (l := Guest.Sites.lqWordsCells) (by native_decide)
  oqFnOdd := small_of_all (l := Guest.Sites.oqFnOddCells) (by native_decide)
  oqFnSibs := small_of_all (l := Guest.Sites.oqFnSibsCells) (by native_decide)
  oqFnArgs := small_of_all (l := Guest.Sites.oqFnArgsCells) (by native_decide)
  oqLoopL0 := small_of_all (l := Guest.Sites.oqLoopL0Cells) (by native_decide)
  oqLoopHeads := small_of_all (l := Guest.Sites.oqLoopHeadsCells) (by native_decide)
  oqLoopRows := small_of_all (l := Guest.Sites.oqLoopRowsCells) (by native_decide)
  oqLoopSibs := small_of_all (l := Guest.Sites.oqLoopSibsCells) (by native_decide)
  l0Row := small_of_all (l := Guest.Sites.l0RowCellsCells) (by native_decide)
  l0Rows := small_of_all (l := Guest.Sites.l0RowsCellsCells) (by native_decide)
  oqFnFirst := small_of_all (l := Guest.Sites.oqFnFirstCells) (by native_decide)

end

end LeanVM.Ram.Price.Dec
