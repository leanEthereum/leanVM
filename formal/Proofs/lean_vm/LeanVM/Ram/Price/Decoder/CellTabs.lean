module

public import LeanVM.Guest.DecodeR.Cells

/-!
# The decoder compiled: the sites' packed cells are small

Every number of every site's table (`cellTabs`) is a word of two cells below `2^14`, or, in the two
tables of shifted place codes (`verify_sub`'s words, the WHIR loops' rows), of two codes whose cell
and shift are below `2^14` (`CodeOk`, `SmallS`): `cellTabs_small`, one kernel check a table, apart
from the links' kit so that an edit there does not check them again.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Guest.DecodeR

@[expose] public section

/-- A site's packed cells: words, each of two cells below `2^14`. -/
def Small (a : Array ℕ) : Prop :=
  ∀ i, a.getD i 0 < 2 ^ 64 ∧ ∀ j < 2, (a.getD i 0 >>> (32 * j)) % 2 ^ 32 < 2 ^ 14

/-- The check of a packed number (`Small`'s). -/
def smallCells (x : ℕ) : Bool :=
  decide (x < 2 ^ 64) && (List.range 2).all fun j ↦ decide ((x >>> (32 * j)) % 2 ^ 32 < 2 ^ 14)

/-- A place code the decoder's reads take: its cell (`c % 2^20`) and its shift (`c / 2^20`) below
`2^14` (`PlaceCode.lean`). -/
def CodeOk (c : ℕ) : Prop := c % 2 ^ 20 < 2 ^ 14 ∧ c / 2 ^ 20 < 2 ^ 14

/-- A site's packed place codes, shifted ones among them: words, each of two codes `CodeOk`. -/
def SmallS (a : Array ℕ) : Prop :=
  ∀ i, a.getD i 0 < 2 ^ 64 ∧ ∀ j < 2, CodeOk ((a.getD i 0 >>> (32 * j)) % 2 ^ 32)

/-- The check of a packed number (`SmallS`'s). -/
def smallSCells (x : ℕ) : Bool :=
  decide (x < 2 ^ 64) && (List.range 2).all fun j ↦
    decide ((x >>> (32 * j)) % 2 ^ 32 % 2 ^ 20 < 2 ^ 14) &&
      decide ((x >>> (32 * j)) % 2 ^ 32 / 2 ^ 20 < 2 ^ 14)

/-- Cells below `2^14` are place codes the reads take. -/
theorem Small.s {a : Array ℕ} (h : Small a) : SmallS a := fun i ↦
  ⟨(h i).1, fun j hj ↦ ⟨by have := (h i).2 j hj; omega, by have := (h i).2 j hj; omega⟩⟩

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

theorem smallS_of_all {l : List ℕ} (h : l.all smallSCells = true) : SmallS l.toArray := by
  have h0 : smallSCells 0 = true := by decide
  intro i
  have hx : smallSCells (l.toArray.getD i 0) = true := by
    unfold Array.getD
    split
    · rename_i hi
      exact List.all_eq_true.1 h _ (List.getElem_mem (by simpa using hi))
    · exact h0
  simp only [smallSCells, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    at hx
  exact ⟨hx.1, fun j hj ↦ hx.2 j hj⟩

/-- **The sites' packed cells are below `2^64`**, every table's. -/
structure TabsSmall (T : CellTabs) : Prop where
  main : Small T.main
  xmssFrame : Small T.xmssFrame
  sphincsFrame : Small T.sphincsFrame
  layerFrame : Small T.layerFrame
  daWords : Small T.daWords
  aggWords : Small T.aggWords
  verifySubWords : SmallS T.verifySubWords
  osWord9 : Small T.osWord9
  osCallWords : Small T.osCallWords
  lqWords : Small T.lqWords
  oqFnOdd : Small T.oqFnOdd
  oqFnSibs : Small T.oqFnSibs
  oqFnArgs : Small T.oqFnArgs
  oqLoopL0 : Small T.oqLoopL0
  oqLoopHeads : Small T.oqLoopHeads
  oqLoopRows : SmallS T.oqLoopRows
  oqLoopSibs : Small T.oqLoopSibs
  l0Row : Small T.l0Row
  l0Rows : Small T.l0Rows
  oqFnFirst : Small T.oqFnFirst
  leanPcsWords : Small T.leanPcsWords
  leanPcsLevelWords : Small T.leanPcsLevelWords
  leanPcsTreeWords : Small T.leanPcsTreeWords
  leanPcsQueriesWords : Small T.leanPcsQueriesWords
  leanPcsLoopWords : Small T.leanPcsLoopWords
  leanPcsLeaf0Row : Small T.leanPcsLeaf0Row
  leanPcsLeaf1Row : Small T.leanPcsLeaf1Row
  leanPcsPathWords : Small T.leanPcsPathWords
  leanPcsWindowWords : Small T.leanPcsWindowWords
  leanPcsPartWords : Small T.leanPcsPartWords

theorem cellTabs_small : TabsSmall cellTabs where
  main := small_of_all (l := Guest.Sites.mainRowCells) (by decide +kernel)
  xmssFrame := small_of_all (l := Guest.Sites.xmssFrameCells) (by decide +kernel)
  sphincsFrame := small_of_all (l := Guest.Sites.sphincsFrameCells) (by decide +kernel)
  layerFrame := small_of_all (l := Guest.Sites.layerFrameCells) (by decide +kernel)
  daWords := small_of_all (l := Guest.Sites.daWordsCells) (by decide +kernel)
  aggWords := small_of_all (l := Guest.Sites.aggWordsCells) (by decide +kernel)
  verifySubWords := smallS_of_all (l := Guest.Sites.verifySubWordsCells) (by decide +kernel)
  osWord9 := small_of_all (l := Guest.Sites.osWord9Cells) (by decide +kernel)
  osCallWords := small_of_all (l := Guest.Sites.osCallWordsCells) (by decide +kernel)
  lqWords := small_of_all (l := Guest.Sites.lqWordsCells) (by decide +kernel)
  oqFnOdd := small_of_all (l := Guest.Sites.oqFnOddCells) (by decide +kernel)
  oqFnSibs := small_of_all (l := Guest.Sites.oqFnSibsCells) (by decide +kernel)
  oqFnArgs := small_of_all (l := Guest.Sites.oqFnArgsCells) (by decide +kernel)
  oqLoopL0 := small_of_all (l := Guest.Sites.oqLoopL0Cells) (by decide +kernel)
  oqLoopHeads := small_of_all (l := Guest.Sites.oqLoopHeadsCells) (by decide +kernel)
  oqLoopRows := smallS_of_all (l := Guest.Sites.oqLoopRowsCells) (by decide +kernel)
  oqLoopSibs := small_of_all (l := Guest.Sites.oqLoopSibsCells) (by decide +kernel)
  l0Row := small_of_all (l := Guest.Sites.l0RowCellsCells) (by decide +kernel)
  l0Rows := small_of_all (l := Guest.Sites.l0RowsCellsCells) (by decide +kernel)
  oqFnFirst := small_of_all (l := Guest.Sites.oqFnFirstCells) (by decide +kernel)
  leanPcsWords := small_of_all (l := Guest.Sites.leanPcsWordsCells) (by decide +kernel)
  leanPcsLevelWords := small_of_all (l := Guest.Sites.leanPcsLevelWordsCells) (by decide +kernel)
  leanPcsTreeWords := small_of_all (l := Guest.Sites.leanPcsTreeWordsCells) (by decide +kernel)
  leanPcsQueriesWords := small_of_all (l := Guest.Sites.leanPcsQueriesWordsCells) (by decide +kernel)
  leanPcsLoopWords := small_of_all (l := Guest.Sites.leanPcsLoopWordsCells) (by decide +kernel)
  leanPcsLeaf0Row := small_of_all (l := Guest.Sites.leanPcsLeaf0RowCells) (by decide +kernel)
  leanPcsLeaf1Row := small_of_all (l := Guest.Sites.leanPcsLeaf1RowCells) (by decide +kernel)
  leanPcsPathWords := small_of_all (l := Guest.Sites.leanPcsPathWordsCells) (by decide +kernel)
  leanPcsWindowWords := small_of_all (l := Guest.Sites.leanPcsWindowWordsCells) (by decide +kernel)
  leanPcsPartWords := small_of_all (l := Guest.Sites.leanPcsPartWordsCells) (by decide +kernel)

end

end LeanVM.Ram.Price.Dec
