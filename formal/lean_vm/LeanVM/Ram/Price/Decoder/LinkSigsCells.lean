module

public import LeanVM.Ram.Price.Decoder.LinkSigsReads

/-!
# Compiled prices: the sites' cells below `2^64`

The readers' cells are packed four to a number of `64` bits (`Guest/Sites/Cells.lean`), so a
cell's shift and mask cost at most `word` (`siteAt_le`): every packed number of every site is below
`2^64` (**`cellTabs_small`**), as is every lane of the logarithm's table (**`gLanes_lt`**), each
checked once by the kernel.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Guest.DecodeR LeanVM.Guest.Sites LeanVM.Guest.Fast

@[expose] public section

/-- Every site's packed cells below `2^64`. -/
structure SmallTabs (T : CellTabs) : Prop where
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
  oqFnHeads : Small T.oqFnHeads
  oqFnRows : Small T.oqFnRows
  oqFnSibs : Small T.oqFnSibs
  oqFnArgs : Small T.oqFnArgs
  oqLoopHeads : Small T.oqLoopHeads
  oqLoopRows : Small T.oqLoopRows
  oqLoopSibs : Small T.oqLoopSibs

theorem small_of_all {l : List ℕ} (h : l.all (· < 2 ^ 64) = true) : Small l.toArray := by
  intro i
  unfold Array.getD
  split
  · have := List.all_eq_true.1 h _ (List.getElem_mem (l := l) (by simpa using ‹_›))
    simpa using this
  · norm_num

/-- **The sites' packed cells, each below `2^64`.** -/
theorem cellTabs_small : SmallTabs cellTabs where
  main := small_of_all (by decide +kernel : mainRowCells.all (· < 2 ^ 64) = true)
  xmssWins := small_of_all (by decide +kernel : xmssWinsCells.all (· < 2 ^ 64) = true)
  xmssRhos := small_of_all (by decide +kernel : xmssRhosCells.all (· < 2 ^ 64) = true)
  xmssDigits := small_of_all (by decide +kernel : xmssDigitsCells.all (· < 2 ^ 64) = true)
  xmssStartsIds := small_of_all (by decide +kernel : xmssStartsIds.all (· < 2 ^ 64) = true)
  xmssStartsCls := small_of_all (by decide +kernel : xmssStartsCls.all (· < 2 ^ 64) = true)
  xmssSibs := small_of_all (by decide +kernel : xmssSibsCells.all (· < 2 ^ 64) = true)
  sphincsWords := small_of_all (by decide +kernel : sphincsWordsCells.all (· < 2 ^ 64) = true)
  forsSecrets := small_of_all (by decide +kernel : forsSecretsCells.all (· < 2 ^ 64) = true)
  forsBits := small_of_all (by decide +kernel : forsBitsCells.all (· < 2 ^ 64) = true)
  forsKids := small_of_all (by decide +kernel : forsKidsCells.all (· < 2 ^ 64) = true)
  forsKids1 := small_of_all (by decide +kernel : forsKids1Cells.all (· < 2 ^ 64) = true)
  pathBits := small_of_all (by decide +kernel : pathBitsCells.all (· < 2 ^ 64) = true)
  pathKids := small_of_all (by decide +kernel : pathKidsCells.all (· < 2 ^ 64) = true)
  pathKids1 := small_of_all (by decide +kernel : pathKids1Cells.all (· < 2 ^ 64) = true)
  wotsSels := small_of_all (by decide +kernel : wotsSelsCells.all (· < 2 ^ 64) = true)
  wotsStarts := small_of_all (by decide +kernel : wotsStartsCells.all (· < 2 ^ 64) = true)
  daWords := small_of_all (by decide +kernel : daWordsCells.all (· < 2 ^ 64) = true)
  aggWords := small_of_all (by decide +kernel : aggWordsCells.all (· < 2 ^ 64) = true)
  verifySubWords := small_of_all (by decide +kernel : verifySubWordsCells.all (· < 2 ^ 64) = true)
  osWord9 := small_of_all (by decide +kernel : osWord9Cells.all (· < 2 ^ 64) = true)
  osCallWords := small_of_all (by decide +kernel : osCallWordsCells.all (· < 2 ^ 64) = true)
  lqWords := small_of_all (by decide +kernel : lqWordsCells.all (· < 2 ^ 64) = true)
  oqFnHeads := small_of_all (by decide +kernel : oqFnHeadsCells.all (· < 2 ^ 64) = true)
  oqFnRows := small_of_all (by decide +kernel : oqFnRowsCells.all (· < 2 ^ 64) = true)
  oqFnSibs := small_of_all (by decide +kernel : oqFnSibsCells.all (· < 2 ^ 64) = true)
  oqFnArgs := small_of_all (by decide +kernel : oqFnArgsCells.all (· < 2 ^ 64) = true)
  oqLoopHeads := small_of_all (by decide +kernel : oqLoopHeadsCells.all (· < 2 ^ 64) = true)
  oqLoopRows := small_of_all (by decide +kernel : oqLoopRowsCells.all (· < 2 ^ 64) = true)
  oqLoopSibs := small_of_all (by decide +kernel : oqLoopSibsCells.all (· < 2 ^ 64) = true)

/-- **The logarithm's lanes, each below `2^64`.** -/
theorem gLanes_lt : ∀ x ∈ gLanes, x < 2 ^ 64 := fun x hx ↦ by
  simpa using List.all_eq_true.1 (by decide +kernel : gLanes.all (· < 2 ^ 64) = true) x hx

end

end LeanVM.Ram.Price.Dec
