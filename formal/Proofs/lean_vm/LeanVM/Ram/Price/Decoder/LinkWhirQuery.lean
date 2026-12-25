module

public import LeanVM.Protocol.KeccakHash
public import LeanVM.Ram.Price.Decoder.LinkRead
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# The decoder's readers within their bounds: a query

An opened position's witness off its frame (`queryR`, `Guest/DecodeR/Whir.lean`) compiled, under
`ReadOK`: its path's cells (`siteRun_le`) and their words (`fwList_le`), its record's word, the
path's digests; its row is given, a level-0 row off its row's call's frame (`l0RowR_le`) or a
deeper one off its words (`rowOfWords_le`). **`queryR_le`**: within `queryM`, linear in the
words read.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Decoder LeanVM.Ram.Price.Ext
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR
open LeanVM.CostMachine (Op limbs)

@[expose] public section

/-- **A site's run of `n` cells from `k`**: the range, a cell each. -/
theorem siteRun_le {a : Array ℕ} (ha : SmallS a) {k n : ℕ} (hk : k + n < 2 ^ 63) :
    Auto.LeanVM.Guest.DecodeR.siteRun.c0.price a k n ≤ n * 1200 + 1000 := by
  have h1 := Sharp.rangeLoop_le (n := n) (by omega) []
  have h2 := map_le (fun j ↦ siteAt a (k + j))
    (fun j ↦ Auto.LeanVM.Guest.DecodeR.siteRun.c0.lam0.price a k j + capture 2) (c := 300)
    (List.range n) fun j hj ↦ by
      have := List.mem_range.1 hj
      have := siteAt_le_s ha (k := k + j) (by omega)
      rw [Auto.LeanVM.Guest.DecodeR.siteRun.c0.lam0.price_eq]
      bound_ops
      link_norm
      link_omega
  rw [Auto.LeanVM.Guest.DecodeR.siteRun.c0.price_eq]
  rw [List.length_range] at h2
  link_norm
  link_omega

/-! ## The rows -/

theorem length_flatten_limbs : ∀ row : List E,
    (row.map fun x : E ↦ [x.limb 0, x.limb 1]).flatten.length = 2 * row.length
  | [] => rfl
  | x :: row => by
    rw [List.map_cons, List.flatten_cons, List.length_append, length_flatten_limbs row]
    simp only [List.length_cons, List.length_nil]
    omega

/-- **A deeper row's `K` words off its words**: both limbs of each. -/
theorem rowOfWords_le (row : List E) :
    Auto.LeanVM.Guest.DecodeR.rowOfWords.c0.price row ≤ row.length * 2500 + 2000 := by
  have h2 := map_le (fun x : E ↦ [x.limb 0, x.limb 1])
    (fun x ↦ Auto.LeanVM.Guest.DecodeR.rowOfWords.c0.lam0.price x + capture 0) (c := 200) row
    fun x _ ↦ by
      rw [Auto.LeanVM.Guest.DecodeR.rowOfWords.c0.lam0.price_eq]; link_norm; link_omega
  have h3 := flatten_le (row.map fun x : E ↦ [x.limb 0, x.limb 1])
  have hf := length_flatten_limbs row
  rw [hf, List.length_map] at h3
  rw [Auto.LeanVM.Guest.DecodeR.rowOfWords.c0.price_eq]
  link_norm
  link_omega

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

/-- **A level-0 row** off its row's call's frame: `z < 2^64` zeros, then the low limbs of the
words at the cells `rowC`. -/
theorem l0RowR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (fr : Option K) {z : ℕ} (hz : z < 2 ^ 64)
    {rowC : List ℕ} (hr : ∀ c ∈ rowC, c < 2 ^ 14) :
    Auto.LeanVM.Guest.DecodeR.l0RowR.c0.price d L fr z rowC ≤
      rowC.length * (cW + 2100) + z * 900 + 2000 := by
  have e1 := fwList_le h fr rowC hr
  have e2 := replicate_le (0 : K) z hz
  have e3 := map_le (fun x : E ↦ x.limb 0)
    (fun x ↦ Auto.LeanVM.Guest.DecodeR.l0RowR.c0.lam0.price x + capture 0) (c := 100)
    (fwList d L fr rowC) fun x _ ↦ by
      rw [Auto.LeanVM.Guest.DecodeR.l0RowR.c0.lam0.price_eq]; link_norm; link_omega
  have e4 := append_le ((fwList d L fr rowC).map fun x ↦ x.limb 0) (List.replicate z (0 : K))
  rw [Auto.LeanVM.Guest.DecodeR.l0RowR.c0.price_eq]
  simp only [List.length_replicate, length_fwList] at *
  link_norm
  simp only [Nat.mul_add] at *
  link_omega

/-! ## A query -/

/-- A digest of its two halves (`digestFromHalves`). -/
theorem digestFromHalves_le (p : E × E) :
    Auto.LeanVM.Protocol.KeccakHash.digestFromHalves.c0.price p ≤ 500 := by
  rw [Auto.LeanVM.Protocol.KeccakHash.digestFromHalves.c0.price_eq]
  link_norm
  omega

/-- **An opened position's bound**: `ns` path cells read, its record's word, the path's `P`
digests. -/
def queryM (cW ns P : ℕ) : ℕ := ns * (cW + 1500) + cW + 1900 * P + 21000

/-- **An opened position's witness off its frame**, its record and its row given: within
`queryM`. -/
theorem queryR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (pd : ℕ) (hD : pd ≤ 40)
    (fo : Option K) (query : E) (row : List K) {sibC : List ℕ} (hsb : ∀ c ∈ sibC, c < 2 ^ 14) :
    Auto.LeanVM.Guest.DecodeR.queryR.c0.price d L pd fo query row sibC ≤
      queryM cW sibC.length pd := by
  have e2 := fwList_le h fo sibC hsb
  have p1 := cellPow_le_small (c := 0) (by omega)
  have w1 := h.word (query.limb 0 * addressOfIndex 0)
  have e11 := Sharp.rangeLoop_le (n := pd) (by omega) []
  have e12 := map_le (fun l ↦ Guest.B1.digestOfCells ((fwList d L fo sibC).toArray.getD (2 * l) 0)
      ((fwList d L fo sibC).toArray.getD (2 * l + 1) 0))
    (fun l ↦ Auto.LeanVM.Guest.DecodeR.queryR.c0.lam0.price (fwList d L fo sibC).toArray l +
      capture 1) (c := 1000) (List.range pd) fun l hl' ↦ by
      have := List.mem_range.1 hl'
      have := digestFromHalves_le ((fwList d L fo sibC).toArray.getD (2 * l) 0,
        (fwList d L fo sibC).toArray.getD (2 * l + 1) 0)
      rw [Auto.LeanVM.Guest.DecodeR.queryR.c0.lam0.price_eq]
      bound_ops
      link_norm
      link_omega
  rw [Auto.LeanVM.Guest.DecodeR.queryR.c0.price_eq]
  simp only [List.length_range, length_fwList] at *
  unfold queryM
  link_norm
  simp only [Nat.mul_add] at *
  link_omega

end

end LeanVM.Ram.Price.Dec
