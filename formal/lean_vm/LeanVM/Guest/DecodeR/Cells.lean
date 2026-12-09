module

public import LeanVM.Guest.DecodeR.Read
import LeanVM.ToMathlib.List
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.da_verify
import LeanVM.Guest.Data.ValNames.aggregate_claims
import LeanVM.Guest.Data.ValNames.main_loop2
public import LeanVM.Guest.Sites.Cells
import LeanVM.Guest.DecoderTables.LanesCheck
public import LeanVM.Guest.DecoderTables.Lanes
import LeanVM.Guest.SoundFacts

/-!
# The sites' cells, as the readers read them

The readers of `decodeSites` read a frame's words at the cells of the decoder's frame reads
(`Guest/Sites/Inventory.lean`), never through a table of every function's cells: `cellTabs`, each
site's packed cells (`Sites/Cells.lean`, four 16-bit cells a number) as an array, built once.
They read them only by `siteAt` (one cell: a number, a shift and a mask, `siteAt_toArray`) and
`siteList` (a site's first cells), and this module turns each site's fact (`Site.Ok`, its `_ok`,
given `Facts.conts`) into theirs: `siteAt_rows`, `siteAt_line`, `siteAt_pts`,
`siteList_line`. A change of the sites' layout is a change here.
-/

/-!
## The sites' cells are the frame-cell table's

The functional decoder reads a frame's word of function `j`'s value `v` at `locAt j v`, off the
packed table of every function's cells (`Guest/DecoderTables/Lanes.lean`). That is the certificate's
cell `cellOf j v` (`locAt_eq_cellOf`), which each site's literal holds at its reads
(`Sites/Cells.lean`), given that the certificates' windows are consecutive (`conts`, the static
checks'): the sites' cells read what the table does.
-/

namespace LeanVM.Guest.Sites

open LeanVM.Guest.Exec LeanVM.Guest.Check LeanVM.Guest.Fast LeanVM.Guest.DecoderTables

@[expose] public section

/-- **The packed table's cell is the certificate's.** -/
theorem locAt_eq_cellOf {j : ℕ} (hj : j < nFns) (i : ℕ) : locAt j i = cellOf j i := by
  rw [locAt_eq (by rw [guestLocsList_length]; exact hj), guestLocsList_eq j hj]
  rfl

/-- **Every certificate's windows are consecutive**: a function's by its static checks; there are
none in `__jump_tables`' certificate and past the functions. -/
theorem conts : Conts := by
  intro j
  rcases Nat.lt_or_ge j nFns with h | h
  · rcases Nat.eq_zero_or_pos j with rfl | h1
    · exact ⟨rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    · exact (End.staticOk_of h1 h).cont
  · have hd : listElementOrDefault Data.certs j default = default :=
      nth_of_le (End.certs_length ▸ h)
    unfold certOf
    rw [hd]
    exact ⟨rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

end

end LeanVM.Guest.Sites

namespace LeanVM.Guest.DecodeR

open LeanVM.Guest.Sites

@[expose] public section

/-- **The sites' packed cells**, one array a site (`Sites.all`'s order). -/
structure CellTabs where
  main : Array ℕ
  xmssWords : Array ℕ
  xmssStarts : Array ℕ
  xmssSibs : Array ℕ
  sphincsWords : Array ℕ
  forsSecrets : Array ℕ
  forsSibs : Array ℕ
  layerSibs : Array ℕ
  wotsGroups : Array ℕ
  wotsStarts : Array ℕ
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

/-- **The sites' packed cells**, built from the literals. -/
def cellTabs : CellTabs :=
  ⟨mainRowCells.toArray, xmssWordsCells.toArray, xmssStartsCells.toArray, xmssSibsCells.toArray,
    sphincsWordsCells.toArray, forsSecretsCells.toArray, forsSibsCells.toArray,
    layerSibsCells.toArray, wotsGroupsCells.toArray, wotsStartsCells.toArray, daWordsCells.toArray,
    aggWordsCells.toArray, verifySubWordsCells.toArray, osWord9Cells.toArray,
    osCallWordsCells.toArray, lqWordsCells.toArray, oqFnOddCells.toArray, oqFnSibsCells.toArray,
    oqFnArgsCells.toArray, oqLoopL0Cells.toArray, oqLoopHeadsCells.toArray,
    oqLoopRowsCells.toArray, oqLoopSibsCells.toArray, l0RowCellsCells.toArray,
    l0RowsCellsCells.toArray, oqFnFirstCells.toArray⟩

/-- **A site's cell `k`**: its number `k / 4`, shifted and masked (`Sites.cell`). -/
def siteAt (a : Array ℕ) (k : ℕ) : ℕ := a.getD (k / 4) 0 >>> (16 * (k % 4)) &&& 65535

theorem siteAt_toArray (cs : List ℕ) (k : ℕ) : siteAt cs.toArray k = cell cs k := by
  rw [siteAt, cell, List.getD_toArray]

/-- A site's first `n` cells. -/
def siteList (a : Array ℕ) (n : ℕ) : List ℕ := (List.range n).map (siteAt a)

section Fused

open LeanVM.Parameters LeanVM.Semantics LeanVM.Ram

variable {κ : ℕ}

/-- The words at a site's cells `k, k + 1, …`, `n` of them, off the frame `fo`, read cell by cell
(`fwList` over `siteList`, `fwSitesFrom_zero`): no list of cells built. -/
def fwSitesFrom (d : Dict) (L : MemoryImage κ) (fo : Option K) (a : Array ℕ) : ℕ → ℕ → List E
  | _, 0 => []
  | k, n + 1 => fwR d L fo (siteAt a k) :: fwSitesFrom d L fo a (k + 1) n

theorem fwSitesFrom_eq (d : Dict) (L : MemoryImage κ) (fo : Option K) (a : Array ℕ) :
    ∀ n k, fwSitesFrom d L fo a k n = (List.range' k n).map fun j ↦ fwR d L fo (siteAt a j)
  | 0, _ => rfl
  | n + 1, k => by
    rw [fwSitesFrom, fwSitesFrom_eq d L fo a n (k + 1), List.range'_succ, List.map_cons]

@[simp] theorem length_fwSitesFrom (d : Dict) (L : MemoryImage κ) (fo : Option K) (a : Array ℕ) :
    ∀ n k, (fwSitesFrom d L fo a k n).length = n
  | 0, _ => rfl
  | n + 1, k => congrArg (· + 1) (length_fwSitesFrom d L fo a n (k + 1))

theorem fwSitesFrom_zero (d : Dict) (L : MemoryImage κ) (fo : Option K) (a : Array ℕ) (n : ℕ) :
    fwSitesFrom d L fo a 0 n = fwList d L fo (siteList a n) := by
  rw [fwSitesFrom_eq, siteList, fwList_map, List.range_eq_range']

end Fused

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

/-- Past `main`'s cells, its packed cells are `0`. -/
theorem main_pad :
    ((List.range' (LeanVM.Guest.DecoderTables.guestLocsList.getD (fn_idx% «main») []).length
      (4 * mainRowCells.length)).all fun v ↦ cell mainRowCells v == 0) = true := by
  decide +kernel

theorem main_at (k : ℕ) : siteAt cellTabs.main k = cellOf (fn_idx% «main») k := by
  rw [show cellTabs.main = mainRowCells.toArray from rfl, siteAt_toArray]
  have hL : (certOf (fn_idx% «main»)).locs.length =
      (LeanVM.Guest.DecoderTables.guestLocsList.getD (fn_idx% «main») []).length := by
    rw [LeanVM.Guest.DecoderTables.guestLocsList_eq _ (by decide)]
  by_cases hk : k < (certOf (fn_idx% «main»)).locs.length
  · exact ((mainRow_ok conts).whole hk).symm
  · rw [cellOf, List.getD_eq_default _ _ (by omega)]
    by_cases h4 : k < (LeanVM.Guest.DecoderTables.guestLocsList.getD (fn_idx% «main») []).length +
        4 * mainRowCells.length
    · have := List.all_eq_true.mp main_pad k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      simpa using this
    · rw [cell, List.getD_eq_default _ _ (by omega), Nat.zero_shiftRight, Nat.zero_and]

theorem aggWords_at :
    siteAt cellTabs.aggWords 0 =
      cellOf (fn_idx% aggregate_claims) (val% «aggregate_claims» "bc_msgs") ∧
    siteAt cellTabs.aggWords 1 =
      cellOf (fn_idx% aggregate_claims) (val% «aggregate_claims» "bytecode_star") :=
  ⟨siteAt_line (aggWords_ok conts) (k := 0) (by omega),
    siteAt_line (aggWords_ok conts) (k := 1) (by omega)⟩

/-! ## leanXMSS's sites -/

section Xmss

open LeanVM.Guest.Fast LeanVM.Guest.Exec

theorem xmssWords_list : siteList cellTabs.xmssWords 31 =
    (List.range 31).map fun k ↦ cellOf (fn_idx% main_loop2) (lxWords.getD k 0) :=
  (siteList_line (xmssWords_ok conts)).trans (List.map_congr_left fun _ _ ↦ by rw [getN_eq])

/-- Cell `j` of chain `i`'s start in `main_loop2`'s frame at arm `k`. -/
theorem xmssStarts_at {i k j : ℕ} (hi : i < 72) (hk : k < 64) (hj : j < 2) :
    siteAt cellTabs.xmssStarts (64 * (2 * i + j) + k) = cellOf (fn_idx% main_loop2)
      (lxStartBase.getD (i / 3) 0 + j + offAt lxStartRel (3 * lxTabIdx (i / 3) + i % 3) k) := by
  rw [show 64 * (2 * i + j) + k = (2 * i + j) * 64 + k by omega]
  refine (siteAt_rows (xmssStarts_ok conts) (by omega) hk).trans ?_
  have e1 : (2 * i + j) / 2 = i := by omega
  have e2 : (2 * i + j) % 2 = j := by omega
  rw [xmssStartRow, natSeq_eq, e1, e2, row_val, getN_eq, getN_eq, offAt]

theorem length_lxSibRel : ∀ z < 32, (lxSibRel.getD (lxSibIdx z) []).length = lxSibArms z := by
  decide +kernel

/-- Cell `j` of level `z`'s sibling, at every arm `k` of its window. -/
theorem xmssSibs_at {z k j : ℕ} (hz : z < 32) (hk : k < lxSibArms z) (hj : j < 2) :
    siteAt cellTabs.xmssSibs (2 * z + j) = cellOf (fn_idx% main_loop2)
      (lxSibBase.getD (lxSibWin z) 0 + j + offAt lxSibRel (lxSibIdx z) k) := by
  have hk' : k < 256 := hk.trans_le (by unfold lxSibArms; split <;> omega)
  have h := Site.Ok.arms (xmssSibs_ok conts) (q := 2 * z + j) (by omega) hk'
  have e1 : (2 * z + j) / 2 = z := by omega
  have e2 : (2 * z + j) % 2 = j := by omega
  rw [xmssSibRow, natSeq_eq, e1, e2, row_val, getN_eq, getN_eq, padArms,
    List.getD_append _ _ _ _ (by rw [length_lxSibRel z hz]; exact hk)] at h
  rw [show cellTabs.xmssSibs = xmssSibsCells.toArray from rfl, siteAt_toArray]
  exact h.symm

end Xmss

/-! ## leanSPHINCS's sites -/

section Sphincs

open LeanVM.Guest.Fast LeanVM.Guest.Exec LeanVM.Guest.B1.Sig

theorem sphincsWords_list : siteList cellTabs.sphincsWords 41 =
    (List.range 41).map fun k ↦ cellOf (fn_idx% verify_sig_lean_sphincs) (spWords.getD k 0) := by
  refine (siteList_line (sphincsWords_ok conts)).trans ?_
  simp only [getN_eq]
  rfl

/-- Cell `j` of FORS tree `c`'s secret, at every arm `k` of its first window. -/
theorem forsSec_at {c k j : ℕ} (hc : c < 28) (hk : k < 16) (hj : j < 2) :
    siteAt cellTabs.forsSecrets (2 * c + j) =
      cellOf (fn_idx% verify_sig_lean_sphincs) (spFwin.getD (3 * c) 0 + j + spSecRel.getD k 0) := by
  have h := Site.Ok.arms (forsSecrets_ok conts) (q := 2 * c + j) (by omega) hk
  have e1 : (2 * c + j) / 2 = c := by omega
  have e2 : (2 * c + j) % 2 = j := by omega
  rw [forsSecRow, natSeq_eq, e1, e2, row_val, getN_eq] at h
  rw [show cellTabs.forsSecrets = forsSecretsCells.toArray from rfl, siteAt_toArray]
  exact h.symm

/-- Cell `j` of FORS tree `c`'s sibling at height `z`, at every arm `k` of `z`'s window. -/
theorem forsSib_at {c z k j : ℕ} (hc : c < 28) (hz : z < 10) (hk : k < 16) (hj : j < 2) :
    siteAt cellTabs.forsSibs (2 * (10 * c + z) + j) =
      cellOf (fn_idx% verify_sig_lean_sphincs)
        (spFwin.getD (3 * c + pathWin z) 0 + j + offAt spForsRel z k) := by
  have h := Site.Ok.arms (forsSibs_ok conts) (q := 2 * (10 * c + z) + j) (by omega) hk
  have e1 : (2 * (10 * c + z) + j) / 20 = c := by omega
  have e2 : (2 * (10 * c + z) + j) / 2 % 10 = z := by omega
  have e3 : (2 * (10 * c + z) + j) % 2 = j := by omega
  rw [forsSibRow, natSeq_eq, natSeq_eq, e1, e2, e3, row_val, getN_eq, getN_eq] at h
  rw [show cellTabs.forsSibs = forsSibsCells.toArray from rfl, siteAt_toArray]
  exact h.symm

/-- Cell `j` of layer `l`'s sibling at height `z`, at every arm `k` of `z`'s window. -/
theorem layerSib_at {l z k j : ℕ} (hl : l < 3) (hz : z < 10) (hk : k < 16) (hj : j < 2) :
    siteAt cellTabs.layerSibs (2 * (10 * l + z) + j) =
      cellOf (fn_idx% verify_sig_lean_sphincs)
        (spLwin.getD (3 * l + pathWin z) 0 + j + offAt spLayerRel (10 * l + z) k) := by
  have h := Site.Ok.arms (layerSibs_ok conts) (q := 2 * (10 * l + z) + j) (by omega) hk
  have e1 : (2 * (10 * l + z) + j) / 20 = l := by omega
  have e2 : (2 * (10 * l + z) + j) / 2 % 10 = z := by omega
  have e3 : (2 * (10 * l + z) + j) % 2 = j := by omega
  rw [layerSibRow, natSeq_eq, natSeq_eq, e1, e2, e3, row_val, getN_eq, getN_eq] at h
  rw [show cellTabs.layerSibs = layerSibsCells.toArray from rfl, siteAt_toArray]
  exact h.symm

theorem wotsGroups_list : siteList cellTabs.wotsGroups 24 =
    (List.range 24).map fun p ↦ cellOf (fn_idx% sp_wots) (spGroups.getD p 0) := by
  refine (siteList_line (wotsGroups_ok conts)).trans ?_
  simp only [getN_eq]

/-- Cell `j` of chain `i`'s start in `sp_wots`' frame at arm `k`. -/
theorem wotsStarts_at {i k j : ℕ} (hi : i < 72) (hk : k < 64) (hj : j < 2) :
    siteAt cellTabs.wotsStarts (64 * (2 * i + j) + k) = cellOf (fn_idx% sp_wots)
      (spGroups.getD (i / 3) 0 + j + offAt spStartRel (3 * spTabIdx (i / 3) + i % 3) k) := by
  rw [show 64 * (2 * i + j) + k = (2 * i + j) * 64 + k by omega]
  refine (siteAt_rows (wotsStarts_ok conts) (by omega) hk).trans ?_
  have e1 : (2 * i + j) / 2 = i := by omega
  have e2 : (2 * i + j) % 2 = j := by omega
  rw [spStartRow, natSeq_eq, e1, e2, row_val, getN_eq, getN_eq, offAt]

end Sphincs

/-! ## DA's sites -/

section Da

open LeanVM.Guest.Fast

/-- `da_verify`'s words and its callees': key `k < 11`. -/
theorem daWords_head :
    siteAt cellTabs.daWords 0 = cellOf (fn_idx% da_verify) (val% «da_verify» "n_blob_g") ∧
    siteAt cellTabs.daWords 1 = cellOf (fn_idx% da_verify) (val% «da_verify» "weights") ∧
    siteAt cellTabs.daWords 2 = cellOf (fn_idx% da_verify) (val% «da_verify» "roots") ∧
    siteAt cellTabs.daWords 3 = cellOf (fn_idx% da_verify) 8 ∧
    siteAt cellTabs.daWords 4 = cellOf (fn_idx% da_verify_loop0) 4 ∧
    siteAt cellTabs.daWords 5 = cellOf (fn_idx% da_verify_loop0) 5 ∧
    siteAt cellTabs.daWords 6 = cellOf (fn_idx% da_verify_blob) 1 ∧
    siteAt cellTabs.daWords 7 = cellOf (fn_idx% da_verify_blob_loop0) 4 ∧
    siteAt cellTabs.daWords 8 = cellOf (fn_idx% da_verify_blob_loop0) 5 ∧
    siteAt cellTabs.daWords 9 = cellOf (fn_idx% da_verify_blob_loop0) 6 ∧
    siteAt cellTabs.daWords 10 = cellOf (fn_idx% da_verify_blob_loop0) 7 :=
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
    siteAt_pts (daWords_ok conts) (k := 10) (by simp)⟩

/-- The cell check's symbol `j`. -/
theorem daWords_sym {j : ℕ} (hj : j < 128) :
    siteAt cellTabs.daWords (11 + j) = cellOf (fn_idx% da_verify_cell) (j + 1) := by
  refine (siteAt_pts (daWords_ok conts) (by simp; omega)).trans ?_
  simp only [getN_eq]
  rw [List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem?_getD]
  simp [hj]

end Da

/-! ## `verify_sub`'s and WHIR's sites -/

section Whir

open LeanVM.Guest.Fast LeanVM.Guest.Exec LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

theorem verifySubWords_list : siteList cellTabs.verifySubWords 22 =
    (List.range 22).map fun k ↦ cellOf (fn_idx% verify_sub) (vsWords.getD k 0) := by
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
    (ht : t < 6) :
    siteAt cellTabs.lqWords ((j * osMaxCalls + ci) * 6 + t) =
      cellOf (osCallAt j ci).lq ((lqVals (osCallAt j ci).base).getD t 0) := by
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
theorem l0Row_at {z j : ℕ} (hz : z < 64) (hj : j < 64) :
    siteAt cellTabs.l0Row (z * 64 + j) = cellOf (level0RowFns.getD z 1) (2 + j) := by
  refine (siteAt_rows (l0RowCells_ok conts) hz hj).trans ?_
  rw [row_val, getD_range_lt hj]

/-- A level-0 iteration's row `q`'s value `j` in the frame of `level0_rows`' arm `z`. -/
theorem l0Rows_at {z q j : ℕ} (hz : z < 64) (hq : q < 2) (hj : j < 64) :
    siteAt cellTabs.l0Rows ((z * 2 + q) * 64 + j) =
      cellOf (level0RowsFns.getD z 1) (l0Base z q + j) := by
  obtain ⟨h3, h4⟩ := key_div (j := z) hq
  refine (siteAt_rows (l0RowsCells_ok conts) (key_lt hz hq) hj).trans ?_
  simp only [natSeq_eq, h3, h4, row_val, getD_range_lt hj]

end Whir

end

end LeanVM.Guest.DecodeR
