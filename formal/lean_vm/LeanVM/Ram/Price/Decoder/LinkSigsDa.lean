module

public import LeanVM.Ram.Price.Decoder.LinkRead
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Extractor.LinkKit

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
