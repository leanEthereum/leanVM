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
  xmssWins : Small T.xmssWins
  xmssRhos : Small T.xmssRhos
  xmssDigits : Small T.xmssDigits
  xmssStartsIds : Small T.xmssStartsIds
  xmssStartsCls : Small T.xmssStartsCls
  xmssSibs : Small T.xmssSibs
  sphincsWords : Small T.sphincsWords
  forsSecrets : Small T.forsSecrets
  forsBits : Small T.forsBits
  forsKids : Small T.forsKids
  forsKids1 : Small T.forsKids1
  pathBits : Small T.pathBits
  pathKids : Small T.pathKids
  pathKids1 : Small T.pathKids1
  wotsSels : Small T.wotsSels
  wotsStarts : Small T.wotsStarts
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
  main := small_of_all (l := Guest.Sites.mainRowCells) (by decide +kernel)
  xmssWins := small_of_all (l := Guest.Sites.xmssWinsCells) (by decide +kernel)
  xmssRhos := small_of_all (l := Guest.Sites.xmssRhosCells) (by decide +kernel)
  xmssDigits := small_of_all (l := Guest.Sites.xmssDigitsCells) (by decide +kernel)
  xmssStartsIds := small_of_all (l := Guest.Sites.xmssStartsIds) (by decide +kernel)
  xmssStartsCls := small_of_all (l := Guest.Sites.xmssStartsCls) (by decide +kernel)
  xmssSibs := small_of_all (l := Guest.Sites.xmssSibsCells) (by decide +kernel)
  sphincsWords := small_of_all (l := Guest.Sites.sphincsWordsCells) (by decide +kernel)
  forsSecrets := small_of_all (l := Guest.Sites.forsSecretsCells) (by decide +kernel)
  forsBits := small_of_all (l := Guest.Sites.forsBitsCells) (by decide +kernel)
  forsKids := small_of_all (l := Guest.Sites.forsKidsCells) (by decide +kernel)
  forsKids1 := small_of_all (l := Guest.Sites.forsKids1Cells) (by decide +kernel)
  pathBits := small_of_all (l := Guest.Sites.pathBitsCells) (by decide +kernel)
  pathKids := small_of_all (l := Guest.Sites.pathKidsCells) (by decide +kernel)
  pathKids1 := small_of_all (l := Guest.Sites.pathKids1Cells) (by decide +kernel)
  wotsSels := small_of_all (l := Guest.Sites.wotsSelsCells) (by decide +kernel)
  wotsStarts := small_of_all (l := Guest.Sites.wotsStartsCells) (by decide +kernel)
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

end

end LeanVM.Ram.Price.Dec
