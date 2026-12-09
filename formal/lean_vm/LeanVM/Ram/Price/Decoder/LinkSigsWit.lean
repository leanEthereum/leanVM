module

public import LeanVM.Ram.Price.Decoder.LinkSigsKids
import LeanVM.Ram.Price.Decoder.LinkSigsSphincs
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Ram.Price.Decoder.LinkSigsXmss
import LeanVM.Ram.Price.Extractor.LinkKit
import LeanVM.Ram.Price.Decoder.LinkBytes
public import LeanVM.Ram.Price.Decoder.LinkRead
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Decoder.LinkSplit

/-!
# Compiled prices: the direct DA check's matrix

`dvWitR` (`Guest/DecodeR/Da.lean`) reads at most `32` blobs' rows, each of `128` cells of `128`
symbols, every cell off two frames' lookups, the symbols' cells built once: **`dvWit_le`**.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder
open LeanVM.Ram.Auto LeanVM.Ram.Auto.LeanVM.Guest.DecodeR
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Protocol.Verifier
open LeanVM.Ram.Lang (PrimitiveOperation)

@[expose] public section

/-- The `128` symbols' cells. -/
theorem dvSymCells_le {T : CellTabs} (hT : TabsSmall T) : dvSymCells.c0.price T ≤ 127893 := by
  have hm : ∀ f : ℕ → ℕ, List.map.c0.price f (fun j ↦ dvSymCells.c0.lam0.price T j + capture 1)
      (List.range 128) ≤ 128 * (119 + Ext.step) + (case + body) := fun f ↦ by
    simpa using Sharp.map_le f (fun j ↦ dvSymCells.c0.lam0.price T j + capture 1) (c := 119)
      (List.range 128) fun j hj ↦ by
        have := List.mem_range.1 hj
        have := siteAt_le hT.daWords (k := 11 + j) (by omega)
        rw [dvSymCells.c0.lam0.price_eq]
        bound_ops
        link_norm
        omega
  rw [dvSymCells.c0.price_eq]
  bound_by [hm, Sharp.rangeLoop_le]
  link_norm
  omega

theorem mem_dvSymCells_lt {T : CellTabs} (hT : TabsSmall T) {c : ℕ} (h : c ∈ dvSymCells T) :
    c < 2 ^ 14 := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 h
  exact siteAt_lt14 hT.daWords _

@[simp] theorem length_dvSymCells (T : CellTabs) : (dvSymCells T).length = 128 := by
  simp [dvSymCells]

variable {d : Dict} {κ : ℕ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {Dl : ℕ}

/-- A cell's symbols at the cells `sc` (`128` of them, each below `2^14`): the cell loop's
frame, the cell check's, the symbols. -/
theorem dvCellSyms_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) {sc : List ℕ} (hsc : ∀ c ∈ sc, c < 2 ^ 14) (hl : sc.length = 128)
    (a3 b1 x : E) : dvCellSymsR.c0.price T d L sc a3 b1 x ≤ 360000 := by
  have hfw : ∀ fo, fwList.c0.price d L fo sc ≤ 128 * (1074 + 1400) + 60 := fun fo ↦ by
    simpa [hl] using fwList_le (h L) fo sc hsc
  rw [dvCellSymsR.c0.price_eq]
  bound_by [hfw]
  have := fr_le (h L) (fn_idx% da_verify_blob_loop0) [x, a3, b1] [] (w := 3) rfl (by omega)
  have := fr_le (h L) (fn_idx% da_verify_cell) [fwR d L (frR d (fn_idx% da_verify_blob_loop0) [x, a3, b1] []) (siteAt T.daWords 7)]
    [fwR d L (frR d (fn_idx% da_verify_blob_loop0) [x, a3, b1] []) (siteAt T.daWords 8),
      fwR d L (frR d (fn_idx% da_verify_blob_loop0) [x, a3, b1] []) (siteAt T.daWords 9),
      fwR d L (frR d (fn_idx% da_verify_blob_loop0) [x, a3, b1] []) (siteAt T.daWords 10)] (w := 4) rfl (by omega)
  have hfr : ∀ fo k, fwRC.price d L fo (siteAt T.daWords k) ≤ 1074 + 1000 := fun fo k ↦
    fwR_le (h L) fo (siteAt_lt14 hT.daWords k)
  have hs : ∀ k, k < 2 ^ 64 → siteAt.c0.price T.daWords k ≤ 176 := fun k hk ↦
    siteAt_le hT.daWords hk
  bound_by [hfr, hs]
  link_norm
  omega

@[simp] theorem length_dvCellSymsR (T : CellTabs) {κ : ℕ} (L : MemoryImage κ) (sc : List ℕ)
    (a3 b1 x : E) : (dvCellSymsR T d L sc a3 b1 x).length = sc.length := by
  simp [dvCellSymsR]

/-- `n` cells' symbols, a row. -/
theorem dvRowR_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) {sc : List ℕ} (hsc : ∀ c ∈ sc, c < 2 ^ 14) (hl : sc.length = 128)
    (a3 b1 : E) :
    ∀ (x : E) (n : ℕ), n < 2 ^ 64 → dvRowR.c0.price T d L sc a3 b1 x n ≤ n * 385000 + 76
  | x, 0, _ => by
    rw [dvRowR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | x, n + 1, hn => by
    have ih := dvRowR_le h hT L hsc hl a3 b1 (x * gen) n (by omega)
    have := dvCellSyms_le h hT L hsc hl a3 b1 x
    have := Closed.append_le (dvCellSymsR T d L sc a3 b1 x) (dvRowR T d L sc a3 b1 (x * gen) n)
    rw [dvRowR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte, length_dvCellSymsR, hl] at *
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-- Blob `x`'s row: the blob loop's frame, the blob's, `128` cells. -/
theorem dvBlobRow_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) {sc : List ℕ} (hsc : ∀ c ∈ sc, c < 2 ^ 14) (hl : sc.length = 128)
    (a : Array E) (x : E) : dvBlobRowR.c0.price T d L sc a x ≤ 49400000 := by
  have hfr : ∀ fo k, fwRC.price d L fo (siteAt T.daWords k) ≤ 1074 + 1000 := fun fo k ↦
    fwR_le (h L) fo (siteAt_lt14 hT.daWords k)
  have hs : ∀ k, k < 2 ^ 64 → siteAt.c0.price T.daWords k ≤ 176 := fun k hk ↦
    siteAt_le hT.daWords hk
  have hrow : ∀ b1 x, dvRowR.c0.price T d L sc (a.getD 3 0) b1 x 128 ≤ 128 * 385000 + 76 :=
    fun b1 x ↦ dvRowR_le h hT L hsc hl _ b1 x 128 (by omega)
  have := fr_le (h L) (fn_idx% da_verify_loop0) [x, a.getD 0 0, a.getD 1 0, a.getD 2 0] [] (w := 4) rfl (by omega)
  have := fr_le (h L) (fn_idx% da_verify_blob) [a.getD 3 0]
    [fwR d L (frR d (fn_idx% da_verify_loop0) [x, a.getD 0 0, a.getD 1 0, a.getD 2 0] []) (siteAt T.daWords 4),
      fwR d L (frR d (fn_idx% da_verify_loop0) [x, a.getD 0 0, a.getD 1 0, a.getD 2 0] []) (siteAt T.daWords 5)]
    (w := 3) rfl (by omega)
  rw [dvBlobRowR.c0.price_eq]
  bound_by [hfr, hs, hrow]
  link_norm
  omega

/-- `n` blobs' rows. -/
theorem dvRowsR_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) {sc : List ℕ} (hsc : ∀ c ∈ sc, c < 2 ^ 14) (hl : sc.length = 128)
    (a : Array E) :
    ∀ (x : E) (n : ℕ), n < 2 ^ 64 → dvRowsR.c0.price T d L sc a x n ≤ n * 49410000 + 76
  | x, 0, _ => by
    rw [dvRowsR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | x, n + 1, hn => by
    have ih := dvRowsR_le h hT L hsc hl a (x * gen) n (by omega)
    have := dvBlobRow_le h hT L hsc hl a x
    rw [dvRowsR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte] at *
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-- **The direct DA check's matrix off `da_verify`'s frame**: at most `32` blobs' rows. -/
theorem dvWit_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) (fo : Option K) : dvWitRC.price T d L dl₀ pdl₀ fo ≤ 1590000000 + Dl := by
  have := dvSymCells_le hT
  have := siteMap_le hT.daWords (n := 4) (by omega)
  have := fwList_le (h L) fo ((List.range 4).map (siteAt T.daWords)) fun c hc ↦
    mem_siteList_lt hT.daWords (n := 4) hc
  have hg := gLogR_le (h L)
    ((fwList d L fo ((List.range 4).map (siteAt T.daWords))).toArray.getD 0 0)
  have := op_lt_le_word_left (a := 32) (b := gLogR d dl₀
    ((fwList d L fo ((List.range 4).map (siteAt T.daWords))).toArray.getD 0 0)) (by omega)
  have := dvRowsR_le h hT L (sc := dvSymCells T) (fun c hc ↦ mem_dvSymCells_lt hT hc)
    (length_dvSymCells T) (fwList d L fo ((List.range 4).map (siteAt T.daWords))).toArray 1
    (min (gLogR d dl₀ ((fwList d L fo ((List.range 4).map (siteAt T.daWords))).toArray.getD 0 0))
      32) (by omega)
  rw [dvWitRC.price_eq]
  bound_by [Sharp.rangeLoop_le]
  simp only [length_fwList, List.length_map, List.length_range, ite_self] at *
  link_norm
  omega

end

end LeanVM.Ram.Price.Dec

/-!
# Compiled prices: `main`'s witness

The witness (`decWitR`, `Guest/DecodeR/DecodeSites.lean`): the children (`kids_le`), the raw
leanXMSS and leanSPHINCS checks off their frames (`rawXmss_le`, `rawSphincs_le`) at the positions
as `pc`s (`pcsK_le`), split by their cells (`Price/Decoder/LinkSplit.lean`), the direct DA check
(`daOpt_le`), the batching's hints (`aggHints_le`): **`decWit_le`**.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder
open LeanVM.Ram.Auto LeanVM.Ram.Auto.LeanVM.Guest.DecodeR
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Protocol.Verifier
open LeanVM.Ram.Lang (PrimitiveOperation)

@[expose] public section

variable {d : Dict} {κ : ℕ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {Dl : ℕ}

/-! ## The raw signatures -/

@[simp] theorem length_l2ArgsR (T : CellTabs) {κ : ℕ} (L : MemoryImage κ) :
    (l2ArgsR T d L).length = 4 := by
  simp [l2ArgsR, mwList, length_fwList]

@[simp] theorem length_l3ArgsR (T : CellTabs) {κ : ℕ} (L : MemoryImage κ) :
    (l3ArgsR T d L).length = 6 := by
  simp [l3ArgsR, mwList, length_fwList]

/-- **The raw leanXMSS checks of `n` iterations of `main_loop2`**: each its frame (a key of `5`
words), its check. -/
theorem rawXmss_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) (pcs : Array K) {la : List E} (hla : la.length = 4) :
    ∀ (n : ℕ) (x : E), n < 2 ^ 64 → rawXmssR.c0.price T d L pcs la n x ≤ n * 1000000 + 76
  | 0, x, _ => by
    rw [rawXmssR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, x, hn => by
    have ih := rawXmss_le h hT L pcs hla n (x * gen) (by omega)
    have := fr_le (h L) (fn_idx% main_loop2) (x :: la) [] (w := 5) (by simp [hla]) (by omega)
    have := xmssCheck_le h hT L pcs (frR d (fn_idx% main_loop2) (x :: la) [])
    rw [rawXmssR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-- **The raw leanSPHINCS checks of `n` iterations of `main_loop3`**: each its frame (`7` words),
its check. -/
theorem rawSphincs_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) (pcs : Array K) {la : List E} (hla : la.length = 6) :
    ∀ (n : ℕ) (x : E), n < 2 ^ 64 → rawSphincsR.c0.price T d L pcs la n x ≤ n * 4150000 + 76
  | 0, x, _ => by
    rw [rawSphincsR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, x, hn => by
    have ih := rawSphincs_le h hT L pcs hla n (x * gen) (by omega)
    have := fr_le (h L) (fn_idx% main_loop3) (x :: la) [] (w := 7) (by simp [hla]) (by omega)
    have := sphincsCheck_le h hT L pcs (frR d (fn_idx% main_loop3) (x :: la) [])
    rw [rawSphincsR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

@[simp] theorem length_rawXmssR (T : CellTabs) {κ : ℕ} (L : MemoryImage κ) (pcs : Array K)
    (la : List E) : ∀ n x, (rawXmssR T d L pcs la n x).length = n
  | 0, _ => rfl
  | n + 1, _ => congrArg (· + 1) (length_rawXmssR T L pcs la n _)

@[simp] theorem length_rawSphincsR (T : CellTabs) {κ : ℕ} (L : MemoryImage κ) (pcs : Array K)
    (la : List E) : ∀ n x, (rawSphincsR T d L pcs la n x).length = n
  | 0, _ => rfl
  | n + 1, _ => congrArg (· + 1) (length_rawSphincsR T L pcs la n _)

/-- Each raw leanXMSS check's cells are eight. -/
theorem rawXmssR_cells (T : CellTabs) {κ : ℕ} (L : MemoryImage κ) (pcs : Array K) (la : List E) :
    ∀ n x, ∀ r ∈ rawXmssR T d L pcs la n x, r.1.length = 8
  | 0, _, _, hr => by simp [rawXmssR] at hr
  | n + 1, x, r, hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · simp [xmssCheckR]
    · exact rawXmssR_cells T L pcs la n _ r hr

/-- Each raw leanSPHINCS check's cells are eight. -/
theorem rawSphincsR_cells (T : CellTabs) {κ : ℕ} (L : MemoryImage κ) (pcs : Array K)
    (la : List E) : ∀ n x, ∀ r ∈ rawSphincsR T d L pcs la n x, r.1.length = 8
  | 0, _, _, hr => by simp [rawSphincsR] at hr
  | n + 1, x, r, hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · simp [sphincsCheckR, LeanVM.Guest.B1.Sig.spCs]
    · exact rawSphincsR_cells T L pcs la n _ r hr

/-! ## The positions -/

/-- **The positions the decoder reads at**: below `2^19`. -/
structure PcsSmall (P : LeanVM.Guest.End.DecoderPcs) : Prop where
  xmss : ∀ i, P.xmss.getD i 0 < 2 ^ 19
  sphincs : ∀ i, P.sphincs.getD i 0 < 2 ^ 19
  xmssSize : P.xmss.size < 2 ^ 64
  sphincsSize : P.sphincs.size < 2 ^ 64

/-- **Positions as `pc`s** (`pcsK`): a power off the cell tables each. -/
theorem pcsK_le (pcs : Array ℕ) (hs : pcs.size < 2 ^ 64) (hp : ∀ i, pcs.getD i 0 < 2 ^ 19) :
    pcsK.c0.price pcs ≤ pcs.size * 14100 + 1000 := by
  have hm := Sharp.map_le (fun i ↦ addressOfIndex (pcs.getD i 0))
    (fun i ↦ pcsK.c0.lam0.price pcs i + capture 1) (c := 13100) (List.range pcs.size)
    fun i _ ↦ by
      have := cellPow_le (hp i) (by norm_num)
      rw [pcsK.c0.lam0.price_eq]
      link_norm
      omega
  have := Sharp.rangeLoop_le hs []
  rw [pcsK.c0.price_eq]
  simp only [List.length_map, List.length_range] at *
  link_norm
  omega

/-! ## The direct DA check, the hints -/

/-- **The direct DA check**, if `main` asks for it: its claim, its matrix off `da_verify`'s
frame. -/
theorem daOpt_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) : daOptRC.price T d L dl₀ pdl₀ ≤ 1591000000 + 2 * Dl := by
  have hmw : ∀ k, k < 2 ^ 64 → mwC.price T d L k ≤ 1074 + 1400 := fun k hk ↦ mw_le (h L) hT.main hk
  have := gLogR_le (h L) (mw T d L 7)
  have := gLogR_lt d dl₀ (mw T d L 7)
  have := fr_le (h L) (fn_idx% da_verify) [mw T d L (val% «main» "byte_bits")] [mw T d L (val% «main» "root_0"), mw T d L (val% «main» "root_1"), mw T d L (val% «main» "z")] (w := 4) rfl
    (by omega)
  have := dvWit_le h hT L (frR d (fn_idx% da_verify) [mw T d L (val% «main» "byte_bits")] [mw T d L (val% «main» "root_0"), mw T d L (val% «main» "root_1"), mw T d L (val% «main» "z")])
  have := digestOfCells_le (mw T d L (val% «main» "root_0")) (mw T d L (val% «main» "root_1"))
  have := Ext.op_le_word (o := .equal) (a := gLogR d dl₀ (mw T d L 7)) (b := 1) (by omega)
    (by omega) (by decide)
  rw [daOptRC.price_eq]
  bound_by [hmw]
  generalize op .equal (gLogR d dl₀ (mw T d L 7)) 1 = y at *
  generalize gLogR d dl₀ (mw T d L 7) = g7 at *
  by_cases hg : g7 = 1
  · simp only [hg, ↓reduceIte]
    link_norm
    omega
  · simp only [hg, ↓reduceIte]
    link_norm
    omega

/-- The sumcheck's `23` rounds off the words. -/
theorem aggRounds_le (ws : Array E) : aggRoundsR.c0.price ws ≤ 23668 := by
  have hm : ∀ f : ℕ → E × E, List.map.c0.price f (fun k ↦ aggRoundsR.c0.lam0.price ws k + capture 1)
      (List.range 23) ≤ 23 * (139 + Ext.step) + (case + body) := fun f ↦ by
    simpa using Sharp.map_le f (fun k ↦ aggRoundsR.c0.lam0.price ws k + capture 1) (c := 139)
      (List.range 23) fun k hk ↦ by
        have := List.mem_range.1 hk
        rw [aggRoundsR.c0.lam0.price_eq]
        bound_ops
        link_norm
        omega
  rw [aggRoundsR.c0.price_eq]
  bound_by [hm, Sharp.rangeLoop_le]
  link_norm
  omega

/-- **The batching's hints off `aggregate_claims`' frame**: `47` words, the rounds. -/
theorem aggHints_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) (fo : Option K) : aggHintsRC.price T d L fo ≤ 126706 := by
  have hfr : ∀ fo k, fwRC.price d L fo (siteAt T.aggWords k) ≤ 1074 + 1000 := fun fo k ↦
    fwR_le (h L) fo (siteAt_lt14 hT.aggWords k)
  have hs : ∀ k, k < 2 ^ 64 → siteAt.c0.price T.aggWords k ≤ 176 := fun k hk ↦
    siteAt_le hT.aggWords hk
  have := wordsFromR_le (h L) 47 ((fwR d L fo (siteAt T.aggWords 0)).limb 0) (by omega)
  rw [aggHintsRC.price_eq]
  bound_by [hfr, hs, aggRounds_le]
  have hlen : (wordsFromR d L ((fwR d L fo (siteAt T.aggWords 0)).limb 0) 47).length = 47 := by
    rw [wordsFromR_eq d L [], LeanVM.Guest.Fast.wordsFrom_eq]; simp
  rw [hlen]
  link_norm
  omega

/-! ## The regions' tables -/

theorem arr_getD_lt {l : List ℕ} {b : ℕ} (hb : 0 < b) (h : ∀ x ∈ l, x < b) (i : ℕ) :
    l.toArray.getD i 0 < b := by
  unfold Array.getD
  split
  · exact h _ (List.getElem_mem (l := l) (by simpa using ‹_›))
  · exact hb

/-- **A region's coverage table**: its marks below `2^64`, fewer than `2^34`; its slots below
`2^34`. -/
theorem region_coverTable {mk : ℕ → ℕ} {len : ℕ} (hmk : ∀ s, mk s < 2 ^ 64) (hlen : len < 2 ^ 34) :
    Region (LeanVM.Guest.Fast.coverTable (LeanVM.Guest.Fast.regionPairs mk len)) := by
  have hp := LeanVM.Guest.Fast.coverKeys_perm mk len
  have hmem : ∀ p ∈ LeanVM.Guest.Fast.coverKeys (LeanVM.Guest.Fast.regionPairs mk len),
      p.1 < 2 ^ 64 ∧ p.2 < len := fun p hp' ↦ by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (hp.subset hp')
    exact ⟨hmk s, List.mem_range.1 hs⟩
  refine ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩
  · refine arr_getD_lt (by positivity) (fun x hx ↦ ?_) i
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hx
    exact (hmem p hp').1
  · have := hp.length_eq
    simp only [LeanVM.Guest.Fast.coverTable, List.size_toArray, List.length_map,
      LeanVM.Guest.Fast.regionPairs, List.length_range] at this ⊢
    omega
  · refine arr_getD_lt (by positivity) (fun x hx ↦ ?_) i
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hx
    have := (hmem p hp').2
    omega

/-- **The regions' tables `regionsR` builds**, each a region. -/
theorem regionsR_region (T : CellTabs) {κ : ℕ} (L : MemoryImage κ) :
    Region (regionsR T d L dl₀).1 ∧ Region (regionsR T d L dl₀).2 := by
  have hms : ∀ (n i : ℕ), (marksR T d L dl₀ n).getD i 0 < 2 ^ 64 := fun n i ↦ by
    refine arr_getD_lt (by positivity) (fun x hx ↦ ?_) i
    rw [gLogList_eq] at hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    have := gLogR_lt d dl₀ y
    omega
  exact ⟨region_coverTable (fun s ↦ hms _ _) (gLogR_lt _ _ _),
    region_coverTable (fun s ↦ hms _ _) (gLogR_lt _ _ _)⟩

/-! ## The witness -/

/-- **`main`'s witness**, off the regions' tables (`regionsR`, at most `Rg`), its children of
the walks `outs`, the positions `P` as `pc`s: linear in its children, their claims and its raw
checks (`main`'s words `2` and `5`), each check's split (`splitXmssOne_le`,
`splitSphincsOne_le`). -/
theorem decWit_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) {P : LeanVM.Guest.End.DecoderPcs} (hP : PcsSmall P) {Rg : ℕ}
    (outs : List (List UInt8)) (ho : outs.length ≤ 2 ^ 34)
    (hrg : regionsRC.price T d L dl₀ pdl₀ ≤ Rg) :
    decWitRC.price T d L dl₀ pdl₀ P outs ≤
      Rg + kidClaims (decWitR T d L dl₀ P outs).children * 78300 +
        outs.length * (903000 + 2 * Dl) + gLogR d dl₀ (mw T d L 2) * 2600000 +
        gLogR d dl₀ (mw T d L 5) * 7000000 + (P.xmss.size + P.sphincs.size) * 14100 +
        1592200000 + 5 * Dl := by
  obtain ⟨hrx, hrs⟩ := regionsR_region (d := d) (dl₀ := dl₀) T L
  have hmw : ∀ k, k < 2 ^ 64 → mwC.price T d L k ≤ 1074 + 1400 := fun k hk ↦ mw_le (h L) hT.main hk
  have hgl : ∀ x, gLogRC.price d dl₀ pdl₀ x ≤ 306 + Dl + 250 := gLogR_le (h L)
  have h2 := gLogR_lt d dl₀ (mw T d L 2)
  have h5 := gLogR_lt d dl₀ (mw T d L 5)
  have := kids_le h hT L hrx hrs (pdl₀ := pdl₀) outs 0 (by omega)
  have := rawXmss_le h hT L (pcsK P.xmss) (length_l2ArgsR (d := d) T L)
    (gLogR d dl₀ (mw T d L 2)) 1 (by omega)
  have := rawSphincs_le h hT L (pcsK P.sphincs) (length_l3ArgsR (d := d) T L)
    (gLogR d dl₀ (mw T d L 5)) 1 (by omega)
  have := splitXmssOne_le _ (rawXmssR_cells (d := d) T L (pcsK P.xmss) (l2ArgsR T d L)
    (gLogR d dl₀ (mw T d L 2)) 1)
  have := splitSphincsOne_le _ (rawSphincsR_cells (d := d) T L (pcsK P.sphincs) (l3ArgsR T d L)
    (gLogR d dl₀ (mw T d L 5)) 1)
  have := pcsK_le P.xmss hP.xmssSize hP.xmss
  have := pcsK_le P.sphincs hP.sphincsSize hP.sphincs
  have := daOpt_le h hT L
  have := mwList_le (h L) hT.main [val% «main» "meta[2]", val% «main» "lx_slots_g",
    val% «main» "cover", val% «main» "lx_table"] (by simp)
  have := mwList_le (h L) hT.main [val% «main» "meta[5]", val% «main» "lean_sphincs_slots_g",
    val% «main» "sp_cover", val% «main» "meta[2]", val% «main» "lean_sphincs_table",
    val% «main» "byte_bits"] (by simp)
  have := mwList_le (h L) hT.main [6, (val% «main» "child_pi"), (val% «main» "child_fresh"),
    (val% «main» "child_carried"), (val% «main» "defer_stmt"), (val% «main» "s61.e.s0#1")]
    (by simp)
  have := fr_le (h L) (fn_idx% aggregate_claims) (mwList T d L [6, (val% «main» "child_pi"),
    (val% «main» "child_fresh"), (val% «main» "child_carried"), (val% «main» "defer_stmt"),
    (val% «main» "s61.e.s0#1")]) [] (w := 6) (by simp [mwList, length_fwList]) (by omega)
  have := aggHints_le h hT L
    (frR d (fn_idx% aggregate_claims) (mwList T d L [6, (val% «main» "child_pi"),
      (val% «main» "child_fresh"), (val% «main» "child_carried"), (val% «main» "defer_stmt"),
      (val% «main» "s61.e.s0#1")]) [])
  rw [decWitRC.price_eq, l2ArgsR.c0.price_eq, l3ArgsR.c0.price_eq]
  bound_by [hmw, hgl]
  simp only [decWitR, length_rawXmssR, length_rawSphincsR, List.length_cons,
    List.length_nil] at *
  generalize outs.length * (903000 + 2 * Dl) = Y at *
  link_norm
  omega

end

end LeanVM.Ram.Price.Dec
