module

public import LeanVM.Guest.DecodeR.Read
import LeanVM.ToMathlib.List
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«da_verify_blob_loop0»
import LeanVM.Guest.Data.ValNames.«da_verify_blob»
import LeanVM.Guest.Data.ValNames.«da_verify_loop0»
import LeanVM.Guest.Data.ValNames.da_verify
import LeanVM.Guest.Data.ValNames.aggregate_claims
public import LeanVM.Guest.Sites.Cells

/-!
# The sites' cells, as the readers read them

The readers of `decodeSites` read a frame's words at the cells of the decoder's frame reads
(`Guest/Sites/Inventory.lean`), never through a table of every function's place codes:
`cellTabs`, each site's packed codes (`Sites/Cells.lean`, two 32-bit codes a number) as an array,
built once.
They read them only by `siteAt` (one cell: a number, a shift and a mask, `siteAt_toArray`) and
`siteList` (a site's first cells), and this module turns each site's fact (`Site.Ok`, its `_ok`,
given `conts`) into theirs: `siteAt_rows`, `siteAt_line`, `siteAt_pts`,
`siteList_line`. A change of the sites' layout is a change here.
-/

/-!
## The sites' codes are the table's

The functional decoder reads a frame's word of function `j`'s value `v` through its place code
`cellOf j v` (`DecoderTables.guestPlaces`), which each site's literal holds at its reads
(`Sites/Cells.lean`), given that every function's runs of codes are its codes (`conts`, decided
here): the sites' codes read what the table does.
-/

namespace LeanVM.Guest.Sites

open LeanVM.Core LeanVM.Guest.Exec LeanVM.Guest.Fast LeanVM.Guest.DecoderTables

@[expose] public section

/-- **Every run of place codes** but a function's last is of `1024`. -/
theorem runs_full : guestPlacesRuns.all (fun rs ↦ rs.dropLast.all (·.length == 1024)) = true := by
  decide +kernel

theorem conts : Conts := by
  intro j
  constructor
  · have h : guestPlaces.getD j #[] = (guestPlacesList.getD j []).toArray := by
      simp only [guestPlaces, guestPlacesLit, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
        List.getElem?_map, List.getD_eq_getElem?_getD]
      cases guestPlacesList[j]? <;> rfl
    rw [h, List.toList_toArray, guestPlacesList, runsOf, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getD_eq_getElem?_getD]
    cases guestPlacesRuns[j]? <;> rfl
  · intro w hw
    rcases hj : guestPlacesRuns[j]? with _ | rs
    · simp [runsOf, List.getD_eq_getElem?_getD, hj] at hw
    · have hr : runsOf j = rs := by simp [runsOf, List.getD_eq_getElem?_getD, hj]
      rw [hr] at hw ⊢
      have h1 := List.all_eq_true.mp runs_full rs (List.mem_of_getElem? hj)
      have h2 := List.all_eq_true.mp h1 (rs.getD w []) (by
        rw [List.getD_eq_getElem _ _ (by omega), ← List.getElem_dropLast (by simp; omega)]
        exact List.getElem_mem _)
      simpa using h2

end

end LeanVM.Guest.Sites

namespace LeanVM.Guest.DecodeR

open LeanVM.Core LeanVM.Guest.Sites

@[expose] public section

/-- **The sites' packed cells**, one array a site (`Sites.all`'s order). -/
structure CellTabs where
  main : Array ℕ
  xmssFrame : Array ℕ
  sphincsFrame : Array ℕ
  layerFrame : Array ℕ
  daWords : Array ℕ
  aggWords : Array ℕ
  verifySubWords : Array ℕ
  osWord9 : Array ℕ
  osCallWords : Array ℕ
  lqWords : Array ℕ
  oqFnOdd : Array ℕ
  oqFnSibs : Array ℕ
  oqFnArgs : Array ℕ
  oqLoopL0 : Array ℕ
  oqLoopHeads : Array ℕ
  oqLoopRows : Array ℕ
  oqLoopSibs : Array ℕ
  l0Row : Array ℕ
  l0Rows : Array ℕ
  oqFnFirst : Array ℕ
  leanPcsWords : Array ℕ
  leanPcsLevelWords : Array ℕ
  leanPcsTreeWords : Array ℕ
  leanPcsQueriesWords : Array ℕ
  leanPcsLoopWords : Array ℕ
  leanPcsLeaf0Row : Array ℕ
  leanPcsLeaf1Row : Array ℕ
  leanPcsPathWords : Array ℕ
  leanPcsWindowWords : Array ℕ
  leanPcsPartWords : Array ℕ

/-- **The sites' packed cells**, built from the literals. -/
def cellTabs : CellTabs :=
  ⟨mainRowCells.toArray, xmssFrameCells.toArray, sphincsFrameCells.toArray,
    layerFrameCells.toArray, daWordsCells.toArray,
    aggWordsCells.toArray, verifySubWordsCells.toArray, osWord9Cells.toArray,
    osCallWordsCells.toArray, lqWordsCells.toArray, oqFnOddCells.toArray, oqFnSibsCells.toArray,
    oqFnArgsCells.toArray, oqLoopL0Cells.toArray, oqLoopHeadsCells.toArray,
    oqLoopRowsCells.toArray, oqLoopSibsCells.toArray, l0RowCellsCells.toArray,
    l0RowsCellsCells.toArray, oqFnFirstCells.toArray, leanPcsWordsCells.toArray,
    leanPcsLevelWordsCells.toArray, leanPcsTreeWordsCells.toArray, leanPcsQueriesWordsCells.toArray,
    leanPcsLoopWordsCells.toArray, leanPcsLeaf0RowCells.toArray, leanPcsLeaf1RowCells.toArray,
    leanPcsPathWordsCells.toArray, leanPcsWindowWordsCells.toArray, leanPcsPartWordsCells.toArray⟩

/-- **A site's cell `k`**: its number `k / 2`, shifted and masked (`Sites.cell`). -/
def siteAt (a : Array ℕ) (k : ℕ) : ℕ := a.getD (k / 2) 0 >>> (32 * (k % 2)) &&& 4294967295

theorem siteAt_toArray (cs : List ℕ) (k : ℕ) : siteAt cs.toArray k = cell cs k := by
  rw [siteAt, cell, List.getD_toArray]

/-- A site's first `n` cells. -/
def siteList (a : Array ℕ) (n : ℕ) : List ℕ := (List.range n).map (siteAt a)

/-! ## A site's fact, as the readers read it -/

theorem siteAt_rows {n K : ℕ} {r : ℕ → Row} {cs : List ℕ}
    (h : (Site.rows n K r).Ok ((Site.rows n K r).cells cs)) {q k : ℕ} (hq : q < n) (hk : k < K) :
    siteAt cs.toArray (q * K + k) = cellOf (r q).fn ((r q).val k) := by
  rw [siteAt_toArray]
  exact (h.rows hq hk).symm

theorem siteAt_pts {n : ℕ} {f : ℕ → ℕ × ℕ} {cs : List ℕ} (h : (pts n f).Ok ((pts n f).cells cs))
    {k : ℕ} (hk : k < n) : siteAt cs.toArray k = cellOf (f k).1 (f k).2 := by
  have := siteAt_rows (n := n) (K := 1) (r := fun d ↦ ⟨(f d).1, (f d).2, []⟩) h hk (k := 0)
    (by omega)
  simpa [Row.val] using this

theorem siteAt_line {n j : ℕ} {f : ℕ → ℕ} {cs : List ℕ}
    (h : (line n j f).Ok ((line n j f).cells cs)) {k : ℕ} (hk : k < n) :
    siteAt cs.toArray k = cellOf j (f k) := by
  have := siteAt_rows (n := n) (K := 1) (r := fun d ↦ ⟨j, f d, []⟩) h hk (k := 0) (by omega)
  simpa [Row.val] using this

theorem siteList_line {n j : ℕ} {f : ℕ → ℕ} {cs : List ℕ}
    (h : (line n j f).Ok ((line n j f).cells cs)) :
    siteList cs.toArray n = (List.range n).map fun k ↦ cellOf j (f k) :=
  List.map_congr_left fun _ hk ↦ siteAt_line h (List.mem_range.mp hk)

/-- A row read off its offsets: `base + o` for the offset `o` of the list. -/
theorem row_val (j b : ℕ) (os : List ℕ) (k : ℕ) : (Row.mk j b os).val k = b + os.getD k 0 := rfl

/-! ## `main`'s and `aggregate_claims`' sites -/

/-- Past `main`'s codes, its packed cells are `0`. -/
theorem main_pad :
    ((List.range' (LeanVM.Guest.DecoderTables.guestPlaces.getD (fn_idx% «main») #[]).size
      (2 * mainRowCells.length)).all fun v ↦ cell mainRowCells v == 0) = true := by
  decide +kernel

theorem main_at (k : ℕ) : siteAt cellTabs.main k = cellOf (fn_idx% «main») k := by
  rw [show cellTabs.main = mainRowCells.toArray from rfl, siteAt_toArray]
  by_cases hk : k < (LeanVM.Guest.DecoderTables.guestPlaces.getD (fn_idx% «main») #[]).size
  · exact ((mainRow_ok conts).whole hk).symm
  · have hp := main_pad
    unfold cellOf
    generalize LeanVM.Guest.DecoderTables.guestPlaces.getD (fn_idx% «main») #[] = A at hk hp ⊢
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hk)]
    by_cases h4 : k < A.size + 2 * mainRowCells.length
    · have := List.all_eq_true.mp hp k (List.mem_range'_1.mpr ⟨Nat.le_of_not_lt hk, h4⟩)
      simpa using this
    · rw [cell, List.getD_eq_default _ _ (show mainRowCells.length ≤ k / 2 by omega),
        Nat.zero_shiftRight, Nat.zero_and]
      rfl

theorem aggWords_at :
    siteAt cellTabs.aggWords 0 =
      cellOf (fn_idx% aggregate_claims) (val% «aggregate_claims» "bc_msgs") ∧
    siteAt cellTabs.aggWords 1 =
      cellOf (fn_idx% aggregate_claims) (val% «aggregate_claims» "bytecode_star") :=
  ⟨siteAt_line (aggWords_ok conts) (k := 0) (by omega),
    siteAt_line (aggWords_ok conts) (k := 1) (by omega)⟩

/-! ## The signature checks' sites -/

section Sigs

open LeanVM.Guest.Fast

/-- The owner tables hold every entry the readers read. -/
theorem xmssWordsList_size : xWordsSize ≤ xmssWordsList.length := by decide +kernel

theorem spWordsList_size : spWordsSize ≤ spWordsList.length := by decide +kernel

theorem spLayerWordsList_size : slWordsSize ≤ spLayerWordsList.length := by decide +kernel

/-- Entry `j` of leanXMSS's owner table, at its cell. -/
theorem xmssFrame_at {j : ℕ} (hj : j < xWordsSize) :
    siteAt cellTabs.xmssFrame j = cellOf (fn_idx% main_loop3) (xmssWordsList.getD j 0) := by
  rw [show cellTabs.xmssFrame = xmssFrameCells.toArray from rfl, siteAt_line (xmssFrame_ok conts) (hj.trans_le xmssWordsList_size), getN_eq]

/-- Entry `j` of `main_loop4`'s owner table, at its cell. -/
theorem sphincsFrame_at {j : ℕ} (hj : j < spWordsSize) :
    siteAt cellTabs.sphincsFrame j = cellOf (fn_idx% main_loop4) (spWordsList.getD j 0) := by
  rw [show cellTabs.sphincsFrame = sphincsFrameCells.toArray from rfl, siteAt_line (sphincsFrame_ok conts) (hj.trans_le spWordsList_size), getN_eq]

/-- Entry `j` of `sp_layer`'s owner table, at its cell. -/
theorem layerFrame_at {j : ℕ} (hj : j < slWordsSize) :
    siteAt cellTabs.layerFrame j = cellOf (fn_idx% sp_layer) (spLayerWordsList.getD j 0) := by
  rw [show cellTabs.layerFrame = layerFrameCells.toArray from rfl, siteAt_line (layerFrame_ok conts) (hj.trans_le spLayerWordsList_size), getN_eq]

end Sigs

/-! ## DA's sites -/

section Da

open LeanVM.Guest.Fast

/-- `da_verify`'s words and its callees': key `k < 12`. -/
theorem daWords_head :
    siteAt cellTabs.daWords 0 = cellOf (fn_idx% da_verify) (val% «da_verify» "n_blob_g") ∧
    siteAt cellTabs.daWords 1 = cellOf (fn_idx% da_verify) (val% «da_verify» "weights") ∧
    siteAt cellTabs.daWords 2 = cellOf (fn_idx% da_verify) (val% «da_verify» "roots") ∧
    siteAt cellTabs.daWords 3 = cellOf (fn_idx% da_verify_loop0) (val% «da_verify_loop0» "b0") ∧
    siteAt cellTabs.daWords 4 = cellOf (fn_idx% da_verify_loop0) (val% «da_verify_loop0» "b1") ∧
    siteAt cellTabs.daWords 5 = cellOf (fn_idx% da_verify_loop0) (val% «da_verify_loop0» "b2") ∧
    siteAt cellTabs.daWords 6 = cellOf (fn_idx% da_verify_blob) (val% «da_verify_blob» "base") ∧
    siteAt cellTabs.daWords 7 = cellOf (fn_idx% da_verify_blob_loop0) (val% «da_verify_blob_loop0» "d0~4") ∧
    siteAt cellTabs.daWords 8 = cellOf (fn_idx% da_verify_blob_loop0) (val% «da_verify_blob_loop0» "d0") ∧
    siteAt cellTabs.daWords 9 = cellOf (fn_idx% da_verify_blob_loop0) (val% «da_verify_blob_loop0» "d1") ∧
    siteAt cellTabs.daWords 10 = cellOf (fn_idx% da_verify_blob_loop0) (val% «da_verify_blob_loop0» "d2") ∧
    siteAt cellTabs.daWords 11 = cellOf (fn_idx% da_verify_blob_loop0) (val% «da_verify_blob_loop0» "s") :=
  ⟨siteAt_pts (daWords_ok conts) (k := 0) (by simp),
    siteAt_pts (daWords_ok conts) (k := 1) (by simp),
    siteAt_pts (daWords_ok conts) (k := 2) (by simp),
    siteAt_pts (daWords_ok conts) (k := 3) (by simp),
    siteAt_pts (daWords_ok conts) (k := 4) (by simp),
    siteAt_pts (daWords_ok conts) (k := 5) (by simp),
    siteAt_pts (daWords_ok conts) (k := 6) (by simp),
    siteAt_pts (daWords_ok conts) (k := 7) (by simp),
    siteAt_pts (daWords_ok conts) (k := 8) (by simp),
    siteAt_pts (daWords_ok conts) (k := 9) (by simp),
    siteAt_pts (daWords_ok conts) (k := 10) (by simp),
    siteAt_pts (daWords_ok conts) (k := 11) (by simp)⟩

/-- The cell check's symbol `j`. -/
theorem daWords_sym {j : ℕ} (hj : j < 128) :
    siteAt cellTabs.daWords (12 + j) = cellOf (fn_idx% da_verify_cell) (j + 1) := by
  refine (siteAt_pts (daWords_ok conts) (by simp; omega)).trans ?_
  simp only [getN_eq]
  rw [List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem?_getD]
  simp [hj]

end Da

/-! ## `verify_sub`'s and WHIR's sites -/

section Whir

open LeanVM.Guest.Fast LeanVM.Guest.Exec LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

theorem verifySubWords_list : siteList cellTabs.verifySubWords 18 =
    (List.range 18).map fun k ↦ cellOf (fn_idx% verify_sub) (vsWords.getD k 0) := by
  refine (siteList_line (verifySubWords_ok conts)).trans ?_
  simp only [getN_eq]
  rfl

theorem key_lt {j ci len M : ℕ} (hj : j < len) (hci : ci < M) : j * M + ci < len * M := by
  have h1 : j * M + ci + 1 ≤ len * M := by nlinarith
  omega

theorem key_div {j ci M : ℕ} (hci : ci < M) : (j * M + ci) / M = j ∧ (j * M + ci) % M = ci := by
  have hM : 0 < M := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hci, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hci]

theorem osWord9_at {m : ℕ} (hm : m < ligNSizes) :
    siteAt cellTabs.osWord9 m = cellOf (openStackedIdx m) osCur :=
  siteAt_pts (osWord9_ok conts) hm

/-- Every dispatch has six arguments. -/
theorem osCallAt_args (j ci : ℕ) : (osCallAt j ci).args.length = 6 ∨ osCallAt j ci = osNone := by
  rw [osCallAt, getN_eq, getN_eq]
  rcases h : (osCallsTab.getD j []).getD ci osNone with ⟨a, b, c, d, e, f, g, i, k, args, rets⟩
  by_cases hm : ci < (osCallsTab.getD j []).length
  · left
    have hmem : (osCallsTab.getD j []).getD ci osNone ∈ osCallsTab.flatten := by
      refine List.mem_flatten.mpr ⟨osCallsTab.getD j [], ?_, ?_⟩
      · by_cases hj : j < osCallsTab.length
        · rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
        · rw [List.getD_eq_default _ _ (by omega)] at hm; simp at hm
      · rw [List.getD_eq_getElem _ _ hm]; exact List.getElem_mem _
    have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp osCalls_fit).1 _ hmem
    rw [h] at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.1.1.1
  · right
    rw [← h, List.getD_eq_default _ _ (by omega)]

/-- Entry `j`'s dispatch `ci`'s word `t` (`osWord`), in `open_stacked`'s frame. -/
theorem osCallWords_at {j ci t : ℕ} (hj : j < osCallsTab.length) (hci : ci < osMaxCalls)
    (ht : t < 9) :
    siteAt cellTabs.osCallWords ((j * osMaxCalls + ci) * 9 + t) =
      cellOf (openStackedIdx (j % ligNSizes)) (osWord (osCallAt j ci) t) := by
  obtain ⟨h3, h4⟩ := key_div (j := j) hci
  refine (siteAt_rows (osCallWords_ok conts) (key_lt hj hci) ht).trans ?_
  simp only [natSeq_eq, h3, h4, row_val, Nat.zero_add, osWord_eq _ (osCallAt_args j ci)]

/-- The dispatch's `level_queries` word `t` (`lqVals`). -/
theorem lqWords_at {j ci t : ℕ} (hj : j < osCallsTab.length) (hci : ci < osMaxCalls)
    (ht : t < 10) :
    siteAt cellTabs.lqWords ((j * osMaxCalls + ci) * 10 + t) =
      cellOf (osCallAt j ci).lq ((lqVals (osCallAt j ci)).getD t 0) := by
  obtain ⟨h3, h4⟩ := key_div (j := j) hci
  refine (siteAt_rows (lqWords_ok conts) (key_lt hj hci) ht).trans ?_
  simp only [natSeq_eq, h3, h4, row_val, Nat.zero_add]

theorem getD_range_lt {n j : ℕ} (hj : j < n) : (List.range n).getD j 0 = j := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_range]

/-- The first position's word `t` in its function's frame (`oqOddVals`). -/
theorem oqFnOdd_at {sh t : ℕ} (hsh : sh < nShapes) (ht : t < 5) :
    siteAt cellTabs.oqFnOdd (sh * 5 + t) = cellOf (oqRep sh).first (oqOddVals.getD t 0) := by
  refine (siteAt_rows (oqFnOdd_ok conts) hsh ht).trans ?_
  rw [row_val, Nat.zero_add]

theorem oqFnSibs_at {sh j : ℕ} (hsh : sh < nShapes) (hj : j < oqSibMax) :
    siteAt cellTabs.oqFnSibs (sh * oqSibMax + j) =
      cellOf (oqRep sh).first (oqAf + oqSibVal j) := by
  refine (siteAt_rows (oqFnSibs_ok conts) hsh hj).trans ?_
  rw [row_val, oqSibVals, List.getD_map_range _ hj]

theorem oqFnArgs_at {sh t : ℕ} (hsh : sh < nShapes) (ht : t < 9) :
    siteAt cellTabs.oqFnArgs (sh * 9 + t) = cellOf (oqRep sh).fn (oqArgVal (oqS sh) t) := by
  refine (siteAt_rows (oqFnArgs_ok conts) hsh ht).trans ?_
  rw [row_val, Nat.zero_add]
  rfl

/-- The first position's function's argument `t` in `opening_queries`' frame (`oqFirstVals`). -/
theorem oqFnFirst_at {sh t : ℕ} (hsh : sh < nShapes) (ht : t < 8) :
    siteAt cellTabs.oqFnFirst (sh * 8 + t) = cellOf (oqRep sh).fn (oqFirstVals.getD t 0) := by
  refine (siteAt_rows (oqFnFirst_ok conts) hsh ht).trans ?_
  rw [row_val, Nat.zero_add]

/-- A level-0 iteration's word `t` in the loop's frame (`oqL0Vals`). -/
theorem oqLoopL0_at {sh t : ℕ} (hsh : sh < nShapes) (ht : t < 8) :
    siteAt cellTabs.oqLoopL0 (sh * 8 + t) = cellOf (oqRep sh).loop (oqL0Vals.getD t 0) := by
  refine (siteAt_rows (oqLoopL0_ok conts) hsh ht).trans ?_
  rw [row_val, Nat.zero_add]

theorem oqLoopHeads_at {sh q : ℕ} (hsh : sh < nShapes) (hq : q < 2) :
    siteAt cellTabs.oqLoopHeads (sh * 2 + q) = cellOf (oqRep sh).loop (oqQ (oqS sh) q).1 := by
  obtain ⟨h3, h4⟩ := key_div (j := sh) hq
  refine (siteAt_pts (oqLoopHeads_ok conts) (key_lt hsh hq)).trans ?_
  simp only [natSeq_eq, h3, h4]

theorem oqLoopRows_at {sh j : ℕ} (hsh : sh < nShapes) (hj : j < oqRowMax) :
    siteAt cellTabs.oqLoopRows (sh * oqRowMax + j) = cellOf (oqRep sh).loop (oqB0 + j) := by
  refine (siteAt_rows (oqLoopRows_ok conts) hsh hj).trans ?_
  rw [row_val, getD_range_lt hj]

theorem oqLoopSibs_at {sh q j : ℕ} (hsh : sh < nShapes) (hq : q < 2) (hj : j < oqSibMax) :
    siteAt cellTabs.oqLoopSibs ((sh * 2 + q) * oqSibMax + j) =
      cellOf (oqRep sh).loop ((oqQ (oqS sh) q).2 + oqSibVal j) := by
  obtain ⟨h3, h4⟩ := key_div (j := sh) hq
  refine (siteAt_rows (oqLoopSibs_ok conts) (key_lt hsh hq) hj).trans ?_
  simp only [natSeq_eq, h3, h4, row_val, oqSibVals, List.getD_map_range _ hj]

/-- The first position's row value `j` in the frame of `level0_row`'s arm `z`. -/
theorem l0Row_at {z j : ℕ} (hz : z < 128) (hj : j < 32) :
    siteAt cellTabs.l0Row (z * 32 + j) = cellOf (level0RowFns.getD z 1) (l0B + j) := by
  refine (siteAt_rows (l0RowCells_ok conts) hz hj).trans ?_
  rw [row_val, List.getD_map_range _ hj, Nat.zero_add]

/-- A level-0 iteration's row `q`'s value `j` in the frame of `level0_rows`' arm `z`. -/
theorem l0Rows_at {z q j : ℕ} (hz : z < 128) (hq : q < 2) (hj : j < 32) :
    siteAt cellTabs.l0Rows ((z * 2 + q) * 32 + j) =
      cellOf (level0RowsFns.getD z 1) (l0Base z q + j) := by
  obtain ⟨h3, h4⟩ := key_div (j := z) hq
  refine (siteAt_rows (l0RowsCells_ok conts) (key_lt hz hq) hj).trans ?_
  simp only [natSeq_eq, h3, h4, row_val, List.getD_map_range _ hj, Nat.zero_add]

end Whir

/-! ## leanPCS's sites -/

section LeanPcs

open LeanVM.Guest.Fast LeanVM.Guest.Exec LeanVM.Guest.B1 LeanVM.Guest.B1.LeanPcs

/-- Read `t` of `leanPcsWordsList`, at its cell. -/
theorem leanPcsWords_at {t : ℕ} (ht : t < leanPcsWordsList.length) :
    siteAt cellTabs.leanPcsWords t =
      cellOf (leanPcsWordsList.getD t (0, 0)).1 (leanPcsWordsList.getD t (0, 0)).2 := by
  refine (siteAt_pts (leanPcsWords_ok conts) ht).trans ?_
  rw [getN_eq]

/-- Word `t` of `lean_pcs_level`'s specialization of level `i`. -/
theorem leanPcsLevelWords_at {i t : ℕ} (hi : i < 2) (ht : t < 4) :
    siteAt cellTabs.leanPcsLevelWords (i * 4 + t) = cellOf (levelFn i) (leanPcsLevelVals.getD t 0) := by
  refine (siteAt_rows (leanPcsLevelWords_ok conts) hi ht).trans ?_
  rw [row_val, Nat.zero_add]

/-- Word `t` of `lean_pcs_tree`'s specialization of level `i`. -/
theorem leanPcsTreeWords_at {i t : ℕ} (hi : i < 2) (ht : t < 4) :
    siteAt cellTabs.leanPcsTreeWords (i * 4 + t) = cellOf (treeFn i) ((leanPcsTreeVals i).getD t 0) := by
  refine (siteAt_rows (leanPcsTreeWords_ok conts) hi ht).trans ?_
  rw [row_val, Nat.zero_add]

/-- Word `t` of `lean_pcs_queries`' specialization of level `i` at `w` windows. -/
theorem leanPcsQueriesWords_at {i w t : ℕ} (hi : i < 2) (hw1 : 1 ≤ w) (hw4 : w ≤ 4) (ht : t < 2) :
    siteAt cellTabs.leanPcsQueriesWords ((i * 4 + (w - 1)) * 2 + t) =
      cellOf (queriesFn i w) (leanPcsQueriesVals.getD t 0) := by
  obtain ⟨h3, h4⟩ := key_div (j := i) (ci := w - 1) (M := 4) (by omega)
  refine (siteAt_rows (leanPcsQueriesWords_ok conts) (key_lt hi (by omega)) ht).trans ?_
  simp only [natSeq_eq, h3, h4, row_val, Nat.zero_add]
  rw [show w - 1 + 1 = w by omega]

/-- Word `t` of the loop of `lean_pcs_queries`' specialization of level `i` at `w` windows. -/
theorem leanPcsLoopWords_at {i w t : ℕ} (hi : i < 2) (hw1 : 1 ≤ w) (hw4 : w ≤ 4) (ht : t < 3) :
    siteAt cellTabs.leanPcsLoopWords ((i * 4 + (w - 1)) * 3 + t) =
      cellOf (queriesLoopFn i w) (leanPcsLoopVals.getD t 0) := by
  obtain ⟨h3, h4⟩ := key_div (j := i) (ci := w - 1) (M := 4) (by omega)
  refine (siteAt_rows (leanPcsLoopWords_ok conts) (key_lt hi (by omega)) ht).trans ?_
  simp only [natSeq_eq, h3, h4, row_val, Nat.zero_add]
  rw [show w - 1 + 1 = w by omega]

/-- Cell `t` of the row in `lean_pcs_leaf0`'s frame. -/
theorem leanPcsLeaf0Row_at {t : ℕ} (ht : t < leanPcsLanes0 / 2) :
    siteAt cellTabs.leanPcsLeaf0Row t = cellOf (leafFn 0) (leafRowVal 0 + t) :=
  siteAt_line (leanPcsLeaf0Row_ok conts) ht

/-- Cell `t` of the row in `lean_pcs_leaf1`'s frame. -/
theorem leanPcsLeaf1Row_at {t : ℕ} (ht : t < leanPcsRowCells) :
    siteAt cellTabs.leanPcsLeaf1Row t = cellOf (leafFn 1) (leafRowVal 1 + t) :=
  siteAt_line (leanPcsLeaf1Row_ok conts) ht

/-- Word `t` of `lean_pcs_path`'s specialization at the tie `c` and `w` windows (`leanPcsPathVal`). -/
theorem leanPcsPathWords_at {c w t : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) (hc : c < 3 + 6 * w)
    (ht : t < leanPcsPathReads) :
    siteAt cellTabs.leanPcsPathWords (ppPlace c w * leanPcsPathReads + t) =
      cellOf (leanPcsPathName c w) (leanPcsPathVal c w t) := by
  obtain ⟨hi, hs⟩ := ppPlace_shape w hw1 hw4 c hc
  refine (siteAt_rows (leanPcsPathWords_ok conts) (show ppPlace c w < leanPcsPathNames.length from hi)
    ht).trans ?_
  simp only [natSeq_eq, getN_eq, row_val, Nat.zero_add, hs, leanPcsPathVals,
    List.getD_map_range _ ht]
  rfl

/-- Word `t` of `shake_window__L{k}`'s frame (`leanPcsShakeVal`). -/
theorem leanPcsWindowWords_at {k t : ℕ} (hk : k < 64) (ht : t < leanPcsShakeReads) :
    siteAt cellTabs.leanPcsWindowWords (k * leanPcsShakeReads + t) =
      cellOf (shakeWindowNames.getD k 0) (leanPcsShakeVal k qw t) := by
  refine (siteAt_rows (leanPcsWindowWords_ok conts) (show k < shakeWindowNames.length from hk)
    ht).trans ?_
  simp only [natSeq_eq, getN_eq, row_val, Nat.zero_add, leanPcsShakeVals, List.getD_map_range _ ht]

/-- Word `t` of `shake_part__L{a}`'s frame (`leanPcsShakeVal`). -/
theorem leanPcsPartWords_at {a t : ℕ} (ha : a < 62) (ht : t < leanPcsShakeReads) :
    siteAt cellTabs.leanPcsPartWords (a * leanPcsShakeReads + t) =
      cellOf (shakePartNames.getD a 0) (leanPcsShakeVal (partBits a) (partLevels a) t) := by
  refine (siteAt_rows (leanPcsPartWords_ok conts) (show a < shakePartNames.length from ha)
    ht).trans ?_
  simp only [natSeq_eq, getN_eq, row_val, Nat.zero_add, leanPcsShakeVals, List.getD_map_range _ ht]

end LeanPcs

end

end LeanVM.Guest.DecodeR
