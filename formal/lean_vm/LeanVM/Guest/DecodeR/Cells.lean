module

public import LeanVM.Guest.DecodeR.Read
public import LeanVM.Guest.Sites.Cells
import LeanVM.ToMathlib.List
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«da_verify»
import LeanVM.Guest.Data.ValNames.«aggregate_claims»

/-!
# The sites' cells, as the readers read them

The readers of `decodeR2` read a frame's words at the cells of the decoder's frame reads
(`Guest/Sites/Inventory.lean`), never through a table of every function's cells: `cellTabs`, each
site's cells (`Sites/Cells.lean`) as an array, built once. They read them only by `siteAt` (one
cell) and `siteList` (all of a site's), and this module turns each site's fact (`Site.Ok`, its
`_ok`) into theirs: `siteAt_line`, `siteAt_grid`, `siteAt_row`, `siteList_line`,
`siteList_grid`. A change of
the sites' layout (their packing) is a change here.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Guest.Sites

@[expose] public section

/-- **The sites' cells**, one array a site (`Sites.all`'s order). -/
structure CellTabs where
  main : Array ℕ
  xmssWins : Array ℕ
  xmssRhos : Array ℕ
  xmssDigits : Array ℕ
  xmssStarts : Array ℕ
  xmssSibs : Array ℕ
  sphincsWords : Array ℕ
  forsSecrets : Array ℕ
  forsBits : Array ℕ
  forsKids : Array ℕ
  forsKids1 : Array ℕ
  pathBits : Array ℕ
  pathKids : Array ℕ
  pathKids1 : Array ℕ
  wotsSels : Array ℕ
  wotsStarts : Array ℕ
  daWords : Array ℕ
  aggWords : Array ℕ
  verifySubWords : Array ℕ
  osWord9 : Array ℕ
  osCallWords : Array ℕ
  lqWords : Array ℕ
  oqFnHeads : Array ℕ
  oqFnRows : Array ℕ
  oqFnSibs : Array ℕ
  oqFnArgs : Array ℕ
  oqLoopHeads : Array ℕ
  oqLoopRows : Array ℕ
  oqLoopSibs : Array ℕ

/-- **The sites' cells**, built from the literals. -/
noncomputable def cellTabs : CellTabs :=
  ⟨mainRowCells.toArray, xmssWinsCells.toArray, xmssRhosCells.toArray, xmssDigitsCells.toArray,
    xmssStartsCells.toArray, xmssSibsCells.toArray, sphincsWordsCells.toArray,
    forsSecretsCells.toArray, forsBitsCells.toArray, forsKidsCells.toArray,
    forsKids1Cells.toArray, pathBitsCells.toArray, pathKidsCells.toArray, pathKids1Cells.toArray,
    wotsSelsCells.toArray, wotsStartsCells.toArray, daWordsCells.toArray, aggWordsCells.toArray,
    verifySubWordsCells.toArray, osWord9Cells.toArray, osCallWordsCells.toArray,
    lqWordsCells.toArray, oqFnHeadsCells.toArray, oqFnRowsCells.toArray, oqFnSibsCells.toArray,
    oqFnArgsCells.toArray, oqLoopHeadsCells.toArray, oqLoopRowsCells.toArray,
    oqLoopSibsCells.toArray⟩

/-- A site's cell at key `k`. -/
def siteAt (a : Array ℕ) (k : ℕ) : ℕ := a.getD k 0

/-- A site's cells, key by key. -/
def siteList (a : Array ℕ) : List ℕ := a.toList

/-! ## A site's fact, as the readers read it -/

theorem siteAt_line {n j : ℕ} {f : ℕ → ℕ} {cs : List ℕ} (h : (Site.line n j f).Ok cs)
    {k : ℕ} (hk : k < n) : siteAt cs.toArray k = cellOf j (f k) := by
  rw [siteAt, List.getD_toArray]
  exact (h.line hk).symm

theorem siteAt_grid {n arms : ℕ} {f : ℕ → ℕ → ℕ × ℕ} {cs : List ℕ}
    (h : (Site.grid n arms f).Ok cs) {k a : ℕ} (hk : k < n) (ha : a < arms) :
    siteAt cs.toArray k = cellOf (f k a).1 (f k a).2 := by
  rw [siteAt, List.getD_toArray]
  exact (h.cell hk ha).symm

theorem siteAt_row {j : ℕ} {cs : List ℕ} (h : (Site.row j).Ok cs) (k : ℕ) :
    siteAt cs.toArray k = cellOf j k := by
  rw [siteAt, List.getD_toArray]
  exact congrArg (List.getD · k 0) h.symm

theorem siteList_line {n j : ℕ} {f : ℕ → ℕ} {cs : List ℕ} (h : (Site.line n j f).Ok cs) :
    siteList cs.toArray = (List.range n).map fun k ↦ cellOf j (f k) := by
  rw [siteList, List.toList_toArray]
  refine List.ext_getElem (by rw [List.length_map, List.length_range, h.1]) fun k h1 h2 ↦ ?_
  rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0]
  exact (h.line (by simpa using h2)).symm

theorem siteList_grid {n arms : ℕ} {f : ℕ → ℕ → ℕ × ℕ} {cs : List ℕ}
    (h : (Site.grid n arms f).Ok cs) (ha : 0 < arms) :
    siteList cs.toArray = (List.range n).map fun k ↦ cellOf (f k 0).1 (f k 0).2 := by
  rw [siteList, List.toList_toArray]
  refine List.ext_getElem (by rw [List.length_map, List.length_range, h.1]) fun k h1 h2 ↦ ?_
  rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0]
  exact (h.cell (by simpa using h2) ha).symm

/-! ## `main`'s and `aggregate_claims`' sites -/

theorem main_at (k : ℕ) : siteAt cellTabs.main k = cellOf (fn_idx% «main») k :=
  siteAt_row mainRow_ok k

theorem aggWords_at :
    siteAt cellTabs.aggWords 0 =
      cellOf (fn_idx% aggregate_claims) (val% «aggregate_claims» "bc_msgs") ∧
    siteAt cellTabs.aggWords 1 =
      cellOf (fn_idx% aggregate_claims) (val% «aggregate_claims» "bytecode_star") :=
  ⟨siteAt_line aggWords_ok (k := 0) (by omega), siteAt_line aggWords_ok (k := 1) (by omega)⟩

/-! ## leanXMSS's sites -/

open LeanVM.Guest.Fast LeanVM.Guest.Exec in
/-- Chain `i`'s start in layer `layer` at arm `k`. -/
theorem xmssStarts_at {layer i k : ℕ} (hl : layer < 2) (hi : i < 58) (hk : k < 256) :
    siteAt cellTabs.xmssStarts ((layer * 58 + i) * 256 + k) = cellOf (fn_idx% main_loop2)
      (lxGroupBase (lxDigitBase layer + 70) (i / 4) + offAt (lxTabOf (i / 4)) (i % 4) k) := by
  have h := siteAt_line xmssStarts_ok (k := (layer * 58 + i) * 256 + k) (by omega)
  have h1 : Nat.div ((layer * 58 + i) * 256 + k) 256 = layer * 58 + i :=
    (Nat.div_eq_of_lt_le (by omega) (by omega) : ((layer * 58 + i) * 256 + k) / 256 = _)
  have h2 : Nat.mod ((layer * 58 + i) * 256 + k) 256 = k :=
    (by omega : ((layer * 58 + i) * 256 + k) % 256 = k)
  simp only [natSeq_eq, h1, h2] at h
  rwa [lxStart_eq, show (layer * 58 + i) / 58 = layer by omega,
    show (layer * 58 + i) % 58 = i by omega] at h

open LeanVM.Guest.Fast in
theorem xmssWins_list : siteList cellTabs.xmssWins =
    (List.range 4).map fun w ↦ cellOf (fn_idx% main_loop2) (71 + w) :=
  siteList_line xmssWins_ok

open LeanVM.Guest.Fast in
theorem xmssRhos_list : siteList cellTabs.xmssRhos =
    (List.range 2).map fun l ↦ cellOf (fn_idx% main_loop2) (lxRhoCell l) :=
  siteList_line xmssRhos_ok

open LeanVM.Guest.Fast in
theorem xmssDigits_list : siteList cellTabs.xmssDigits =
    (List.range 30).map fun k ↦ cellOf (fn_idx% main_loop2) (lxDigitBase (k / 15) + k % 15) :=
  siteList_line xmssDigits_ok

open LeanVM.Guest.Fast in
/-- Window `k / 8`'s level `k % 8` sibling, at every arm. -/
theorem xmssSibs_list {a : ℕ} (ha : a < 256) : siteList cellTabs.xmssSibs =
    (List.range 32).map fun k ↦ cellOf (fn_idx% main_loop2) (lxSibAt (k / 8) a (k % 8)) := by
  refine (siteList_grid xmssSibs_ok (by omega)).trans (List.map_congr_left fun k hk ↦ ?_)
  have hk := List.mem_range.mp hk
  exact (xmssSibs_ok.2 k hk 0 (by omega)).trans (xmssSibs_ok.2 k hk a ha).symm

/-! ## leanSPHINCS's sites -/

section Sphincs

open LeanVM.Guest.Fast LeanVM.Guest.Exec

theorem sphincsWords_list : siteList cellTabs.sphincsWords =
    (List.range 17).map fun k ↦ cellOf (fn_idx% verify_sig_lean_sphincs) (spWords.getD k 0) := by
  refine (siteList_line sphincsWords_ok).trans ?_
  simp only [getR_eq]
  rfl

theorem forsSecrets_list : siteList cellTabs.forsSecrets =
    (List.range 24).map fun c ↦ cellOf (fn_idx% verify_sig_lean_sphincs) (spForsBase c) :=
  siteList_line forsSecrets_ok

theorem forsBits_list : siteList cellTabs.forsBits = (List.range 240).map fun k ↦
    cellOf (fn_idx% verify_sig_lean_sphincs) (offAt spForsBits (k / 10) (k % 10)) := by
  refine (siteList_line forsBits_ok).trans ?_
  simp only [natSeq_eq, offR_eq]

theorem forsKids_list : siteList cellTabs.forsKids = (List.range 240).map fun k ↦
    cellOf (fn_idx% verify_sig_lean_sphincs) (offAt spForsKids (k / 10) (k % 10)) := by
  refine (siteList_line forsKids_ok).trans ?_
  simp only [natSeq_eq, offR_eq]

theorem forsKids1_list : siteList cellTabs.forsKids1 = (List.range 240).map fun k ↦
    cellOf (fn_idx% verify_sig_lean_sphincs) (offAt spForsKids (k / 10) (k % 10) + 1) := by
  refine (siteList_line forsKids1_ok).trans ?_
  simp only [natSeq_eq, offR_eq]

theorem pathBits_list : siteList cellTabs.pathBits = (List.range 30).map fun k ↦
    cellOf (fn_idx% verify_sig_lean_sphincs) (offAt spPathBits (k / 10) (k % 10)) := by
  refine (siteList_line pathBits_ok).trans ?_
  simp only [natSeq_eq, offR_eq]

theorem pathKids_list : siteList cellTabs.pathKids = (List.range 30).map fun k ↦
    cellOf (fn_idx% verify_sig_lean_sphincs) (offAt spPathKids (k / 10) (k % 10)) := by
  refine (siteList_line pathKids_ok).trans ?_
  simp only [natSeq_eq, offR_eq]

theorem pathKids1_list : siteList cellTabs.pathKids1 = (List.range 30).map fun k ↦
    cellOf (fn_idx% verify_sig_lean_sphincs) (offAt spPathKids (k / 10) (k % 10) + 1) := by
  refine (siteList_line pathKids1_ok).trans ?_
  simp only [natSeq_eq, offR_eq]

theorem wotsSels_list : siteList cellTabs.wotsSels =
    (List.range 22).map fun p ↦ cellOf (fn_idx% sp_wots) (spSel.getD p 0) := by
  refine (siteList_line wotsSels_ok).trans ?_
  simp only [getR_eq]

/-- Chain `i`'s start in `sp_wots`' frame at arm `k`. -/
theorem wotsStarts_at {i k : ℕ} (hi : i < 64) (hk : k < 64) :
    siteAt cellTabs.wotsStarts (64 * i + k) = cellOf (fn_idx% sp_wots) (spStart i k) := by
  refine (siteAt_line wotsStarts_ok (by omega)).trans ?_
  rw [natSeq_eq,
    show (64 * i + k) / 64 = i by omega, show (64 * i + k) % 64 = k by omega]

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
  ⟨siteAt_grid daWords_ok (k := 0) (by simp) (by decide : 0 < 1),
    siteAt_grid daWords_ok (k := 1) (by simp) (by decide : 0 < 1),
    siteAt_grid daWords_ok (k := 2) (by simp) (by decide : 0 < 1),
    siteAt_grid daWords_ok (k := 3) (by simp) (by decide : 0 < 1),
    siteAt_grid daWords_ok (k := 4) (by simp) (by decide : 0 < 1),
    siteAt_grid daWords_ok (k := 5) (by simp) (by decide : 0 < 1),
    siteAt_grid daWords_ok (k := 6) (by simp) (by decide : 0 < 1),
    siteAt_grid daWords_ok (k := 7) (by simp) (by decide : 0 < 1),
    siteAt_grid daWords_ok (k := 8) (by simp) (by decide : 0 < 1),
    siteAt_grid daWords_ok (k := 9) (by simp) (by decide : 0 < 1),
    siteAt_grid daWords_ok (k := 10) (by simp) (by decide : 0 < 1)⟩

/-- The cell check's symbol `j`. -/
theorem daWords_sym {j : ℕ} (hj : j < 128) :
    siteAt cellTabs.daWords (11 + j) = cellOf (fn_idx% da_verify_cell) (j + 1) := by
  refine (siteAt_grid daWords_ok (by simp; omega) (by decide : 0 < 1)).trans ?_
  simp only [getR_eq]
  rw [List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem?_getD]
  simp [hj]

end Da

/-! ## `verify_sub`'s and WHIR's sites -/

section Whir

open LeanVM.Guest.Fast LeanVM.Guest.Exec LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

theorem verifySubWords_list : siteList cellTabs.verifySubWords =
    (List.range 20).map fun k ↦ cellOf (fn_idx% verify_sub) (vsWords.getD k 0) := by
  refine (siteList_line verifySubWords_ok).trans ?_
  simp only [getR_eq]
  rfl

theorem key_lt {j ci len M t T : ℕ} (hj : j < len) (hci : ci < M) (ht : t < T) :
    (j * M + ci) * T + t < len * M * T := by
  have h1 : j * M + ci + 1 ≤ len * M := by nlinarith
  nlinarith

theorem key_div {j ci M t T : ℕ} (hci : ci < M) (ht : t < T) :
    ((j * M + ci) * T + t) / T = j * M + ci ∧ ((j * M + ci) * T + t) % T = t ∧
      (j * M + ci) / M = j ∧ (j * M + ci) % M = ci := by
  have hT : 0 < T := by omega
  have hM : 0 < M := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hT, Nat.div_eq_of_lt ht, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hci, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hci]

theorem osWord9_at {m : ℕ} (hm : m < ligNSizes) :
    siteAt cellTabs.osWord9 m = cellOf (openStackedIdx m) 9 :=
  siteAt_grid osWord9_ok hm (by decide : 0 < 1)

/-- Entry `j`'s dispatch `ci`'s word `t` (`osWord`), in `open_stacked`'s frame. -/
theorem osCallWords_at {j ci t : ℕ} (hj : j < osCallsTab.length) (hci : ci < osMaxCalls)
    (ht : t < 10) :
    siteAt cellTabs.osCallWords ((j * osMaxCalls + ci) * 10 + t) =
      cellOf (openStackedIdx (j % ligNSizes)) (osWord (osCallAt j ci) t) := by
  obtain ⟨h1, h2, h3, h4⟩ := key_div (j := j) hci ht
  refine (siteAt_grid osCallWords_ok (key_lt hj hci ht) (by decide : 0 < 1)).trans ?_
  simp only [natSeq_eq, h1, h2, h3, h4]

/-- The dispatch's `level_queries` words `13`, `15`, `18`, `7`. -/
theorem lqWords_at {j ci t : ℕ} (hj : j < osCallsTab.length) (hci : ci < osMaxCalls)
    (ht : t < 4) :
    siteAt cellTabs.lqWords ((j * osMaxCalls + ci) * 4 + t) =
      cellOf (osCallAt j ci).lq ([13, 15, 18, 7].getD t 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := key_div (j := j) hci ht
  refine (siteAt_grid lqWords_ok (key_lt hj hci ht) (by decide : 0 < 1)).trans ?_
  simp only [natSeq_eq, h1, h2, h3, h4, getR_eq]

theorem oqFnHeads_at {sh : ℕ} (hsh : sh < nShapes) :
    siteAt cellTabs.oqFnHeads sh = cellOf (oqRep sh).fn 16 :=
  siteAt_grid oqFnHeads_ok hsh (by decide : 0 < 1)

theorem oqFnRows_at {sh j : ℕ} (hsh : sh < nShapes) (hj : j < oqRowMax) :
    siteAt cellTabs.oqFnRows (sh * oqRowMax + j) = cellOf (oqRep sh).fn (17 + j) := by
  obtain ⟨-, -, h3, h4⟩ := key_div (j := sh) (t := 0) (T := 1) hj (by omega)
  refine (siteAt_grid oqFnRows_ok (by nlinarith) (by decide : 0 < 1)).trans ?_
  simp only [natSeq_eq, h3, h4]

theorem oqFnSibs_at {sh j : ℕ} (hsh : sh < nShapes) (hj : j < oqSibMax) :
    siteAt cellTabs.oqFnSibs (sh * oqSibMax + j) =
      cellOf (oqRep sh).fn (oqCh (oqS sh) 17 true + j) := by
  obtain ⟨-, -, h3, h4⟩ := key_div (j := sh) (t := 0) (T := 1) hj (by omega)
  refine (siteAt_grid oqFnSibs_ok (by nlinarith) (by decide : 0 < 1)).trans ?_
  simp only [natSeq_eq, h3, h4]

theorem oqFnArgs_at {sh t : ℕ} (hsh : sh < nShapes) (ht : t < 9) :
    siteAt cellTabs.oqFnArgs (sh * 9 + t) = cellOf (oqRep sh).fn (oqArgVal (oqS sh) t) := by
  obtain ⟨-, -, h3, h4⟩ := key_div (j := sh) (t := 0) (T := 1) ht (by omega)
  refine (siteAt_grid oqFnArgs_ok (by nlinarith) (by decide : 0 < 1)).trans ?_
  simp only [natSeq_eq, h3, h4]

theorem oqLoopHeads_at {sh q : ℕ} (hsh : sh < nShapes) (hq : q < 2) :
    siteAt cellTabs.oqLoopHeads (sh * 2 + q) = cellOf (oqRep sh).loop (oqQ (oqS sh) q).1 := by
  obtain ⟨-, -, h3, h4⟩ := key_div (j := sh) (t := 0) (T := 1) hq (by omega)
  refine (siteAt_grid oqLoopHeads_ok (by nlinarith) (by decide : 0 < 1)).trans ?_
  simp only [natSeq_eq, h3, h4]

theorem oqLoopRows_at {sh q j : ℕ} (hsh : sh < nShapes) (hq : q < 2) (hj : j < oqRowMax) :
    siteAt cellTabs.oqLoopRows ((sh * 2 + q) * oqRowMax + j) =
      cellOf (oqRep sh).loop ((oqQ (oqS sh) q).2.1 + j) := by
  obtain ⟨-, -, h3, h4⟩ := key_div (j := sh * 2 + q) (t := 0) (T := 1) hj (by omega)
  have hr : 0 < oqRowMax := by decide
  have h5 : (sh * 2 + q) * oqRowMax + j < nShapes * 2 * oqRowMax := by nlinarith
  refine (siteAt_grid oqLoopRows_ok h5 (by decide : 0 < 1)).trans ?_
  have h6 : ((sh * 2 + q) * oqRowMax + j) / (2 * oqRowMax) = sh := by
    rw [Nat.mul_comm 2, ← Nat.div_div_eq_div_mul, h3]
    omega
  have h7 : ((sh * 2 + q) * oqRowMax + j) / oqRowMax % 2 = q := by
    rw [h3]
    omega
  simp only [natSeq_eq, h6, h7, h4]

theorem oqLoopSibs_at {sh q j : ℕ} (hsh : sh < nShapes) (hq : q < 2) (hj : j < oqSibMax) :
    siteAt cellTabs.oqLoopSibs ((sh * 2 + q) * oqSibMax + j) =
      cellOf (oqRep sh).loop (oqCh (oqS sh) (oqQ (oqS sh) q).2.1 (oqQ (oqS sh) q).2.2 + j) := by
  obtain ⟨-, -, h3, h4⟩ := key_div (j := sh * 2 + q) (t := 0) (T := 1) hj (by omega)
  have hr : 0 < oqSibMax := by decide
  have h5 : (sh * 2 + q) * oqSibMax + j < nShapes * 2 * oqSibMax := by nlinarith
  refine (siteAt_grid oqLoopSibs_ok h5 (by decide : 0 < 1)).trans ?_
  have h6 : ((sh * 2 + q) * oqSibMax + j) / (2 * oqSibMax) = sh := by
    rw [Nat.mul_comm 2, ← Nat.div_div_eq_div_mul, h3]
    omega
  have h7 : ((sh * 2 + q) * oqSibMax + j) / oqSibMax % 2 = q := by
    rw [h3]
    omega
  simp only [natSeq_eq, h6, h7, h4]

end Whir

end

end LeanVM.Guest.DecodeR
