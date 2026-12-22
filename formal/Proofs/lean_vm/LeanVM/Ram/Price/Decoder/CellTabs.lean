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
  have h0 : smallCells 0 = true := by decide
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
  pcsWords : Small T.pcsWords
  pcsLevelWords : Small T.pcsLevelWords
  pcsTreeWords : Small T.pcsTreeWords
  pcsQueriesWords : Small T.pcsQueriesWords
  pcsLoopWords : Small T.pcsLoopWords
  pcsLeaf0Row : Small T.pcsLeaf0Row
  pcsLeaf1Row : Small T.pcsLeaf1Row
  pcsPathWords : Small T.pcsPathWords
  pcsWindowWords : Small T.pcsWindowWords
  pcsPartWords : Small T.pcsPartWords

theorem cellTabs_small : TabsSmall cellTabs where
  main := small_of_all (l := Guest.Sites.mainRowCells) (by decide +kernel)
  xmssFrame := small_of_all (l := Guest.Sites.xmssFrameCells) (by decide +kernel)
  sphincsFrame := small_of_all (l := Guest.Sites.sphincsFrameCells) (by decide +kernel)
  layerFrame := small_of_all (l := Guest.Sites.layerFrameCells) (by decide +kernel)
  daWords := small_of_all (l := Guest.Sites.daWordsCells) (by decide +kernel)
  aggWords := small_of_all (l := Guest.Sites.aggWordsCells) (by decide +kernel)
  verifySubWords := small_of_all (l := Guest.Sites.verifySubWordsCells) (by decide +kernel)
  osWord9 := small_of_all (l := Guest.Sites.osWord9Cells) (by decide +kernel)
  osCallWords := small_of_all (l := Guest.Sites.osCallWordsCells) (by decide +kernel)
  lqWords := small_of_all (l := Guest.Sites.lqWordsCells) (by decide +kernel)
  oqFnOdd := small_of_all (l := Guest.Sites.oqFnOddCells) (by decide +kernel)
  oqFnSibs := small_of_all (l := Guest.Sites.oqFnSibsCells) (by decide +kernel)
  oqFnArgs := small_of_all (l := Guest.Sites.oqFnArgsCells) (by decide +kernel)
  oqLoopL0 := small_of_all (l := Guest.Sites.oqLoopL0Cells) (by decide +kernel)
  oqLoopHeads := small_of_all (l := Guest.Sites.oqLoopHeadsCells) (by decide +kernel)
  oqLoopRows := small_of_all (l := Guest.Sites.oqLoopRowsCells) (by decide +kernel)
  oqLoopSibs := small_of_all (l := Guest.Sites.oqLoopSibsCells) (by decide +kernel)
  l0Row := small_of_all (l := Guest.Sites.l0RowCellsCells) (by decide +kernel)
  l0Rows := small_of_all (l := Guest.Sites.l0RowsCellsCells) (by decide +kernel)
  oqFnFirst := small_of_all (l := Guest.Sites.oqFnFirstCells) (by decide +kernel)
  pcsWords := small_of_all (l := Guest.Sites.pcsWordsCells) (by decide +kernel)
  pcsLevelWords := small_of_all (l := Guest.Sites.pcsLevelWordsCells) (by decide +kernel)
  pcsTreeWords := small_of_all (l := Guest.Sites.pcsTreeWordsCells) (by decide +kernel)
  pcsQueriesWords := small_of_all (l := Guest.Sites.pcsQueriesWordsCells) (by decide +kernel)
  pcsLoopWords := small_of_all (l := Guest.Sites.pcsLoopWordsCells) (by decide +kernel)
  pcsLeaf0Row := small_of_all (l := Guest.Sites.pcsLeaf0RowCells) (by decide +kernel)
  pcsLeaf1Row := small_of_all (l := Guest.Sites.pcsLeaf1RowCells) (by decide +kernel)
  pcsPathWords := small_of_all (l := Guest.Sites.pcsPathWordsCells) (by decide +kernel)
  pcsWindowWords := small_of_all (l := Guest.Sites.pcsWindowWordsCells) (by decide +kernel)
  pcsPartWords := small_of_all (l := Guest.Sites.pcsPartWordsCells) (by decide +kernel)

end

end LeanVM.Ram.Price.Dec
