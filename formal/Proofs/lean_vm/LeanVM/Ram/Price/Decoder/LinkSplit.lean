module

public import LeanVM.Ram.Decoder.CompiledEntry
public import LeanVM.Ram.Price.Kit
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Decoder.LinkBytes
import LeanVM.Ram.Price.Decoder.LinkWalkOpen
import LeanVM.Ram.Price.Extractor.LinkKeys
import LeanVM.Ram.Price.Extractor.LinkKit
import LeanVM.Ram.Price.Extractor.LinkAsmBytes
import LeanVM.Ram.Price.Extractor.LinkAsmRunner

/-!
# Compiled prices: claims of cells

A statement's claim of its five cells (`xmssOfClaimR_le`, `sphincsOfClaimR_le`, within
`claimParse`).
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-! ## Cells' bytes -/

/-- A cell's sixteen claim bytes, its two low limbs': each reader's closure. -/
theorem cellLam_le {pf : E → ℕ}
    (h : ∀ c : E, pf c = field + wordBytesOntoC.price (c.limb 0).lane [] + call 2 + field +
      wordBytesOntoC.price (c.limb 1).lane [] + call 2 +
      List.append.c0.price (c.limb 0).toBytes (c.limb 1).toBytes + call 2 + body) (c : E) :
    pf c ≤ 6000 := by
  have hk : (c.limb 0).toBytes.length = 8 := by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  have := append_le (c.limb 1).toBytes (c.limb 0).toBytes
  rw [h, wordBytesOnto_price, wordBytesOnto_price]
  simp only [hk, loop] at this
  link_norm
  omega

/-- At most eight cells' bytes, as an array, each cell's closure within `4000`. -/
theorem cellsBytes_le {pf : E → ℕ} (hpf : ∀ c, pf c ≤ 6000) {cells : List E}
    (hl : cells.length ≤ 8) :
    closure 0 + List.map.c0.price (fun c ↦ K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1))
        (fun x ↦ pf x + capture 0) cells + call 2 +
      List.flatten.c0.price (cells.map fun c ↦ K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1)) +
        call 1 +
      arrOfList (cells.flatMap fun c ↦ K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1)).length ≤
        260000 := by
  have hm := map_le (fun c ↦ K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1))
    (fun x ↦ pf x + capture 0) (c := 20100) cells fun x _ ↦ by
      have := hpf x
      link_norm
      omega
  have hf := flatten_le (cells.map fun c ↦ K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1))
  rw [← List.flatMap_def, length_flat_cells] at hf
  rw [length_flat_cells]
  simp only [List.length_map] at hm hf ⊢
  link_norm
  omega

/-- A claim's five cells' bytes. -/
theorem nodeCellBytes_le (c : Node.Claim) : Auto.LeanVM.Node.cellBytes.c0.price c ≤ 200000 := by
  have hm := map_le (fun c ↦ K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1))
    (fun x ↦ Auto.LeanVM.Node.cellBytes.c0.lam0.price x + capture 0) (c := 20100) c.toList
    fun x _ ↦ by
      have hk : (x.limb 0).toBytes.length = 8 := by
        simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
      have := append_le (x.limb 1).toBytes (x.limb 0).toBytes
      have := wordBytes_price_le (x.limb 0).lane
      have := wordBytes_price_le (x.limb 1).lane
      simp only [hk, loop] at *
      rw [Auto.LeanVM.Node.cellBytes.c0.lam0.price_eq]
      link_norm
      omega
  have hf := flatten_le (c.toList.map fun c ↦ K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1))
  rw [← List.flatMap_def, length_flat_cells] at hf
  rw [Auto.LeanVM.Node.cellBytes.c0.price_eq]
  simp only [List.length_map, Vector.length_toList] at hm hf ⊢
  link_norm
  omega


/-! ## A statement's claim of its five cells -/

/-- **A statement's claim read off its five cells**: their bytes, then the key's and the message's
`40` each. -/
abbrev claimParse : ℕ := 350000

/-- `40` bytes of an array at two ranges. -/
theorem vec40Of_le (bs : Array UInt8) {e a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    Auto.LeanVM.Ram.Decoder.vec40Of.c0.price bs e a b ≤ 27000 := by
  have hf := ofFnFrom_zero_le (n := 40) (c := 200)
    (fun i : Fin 40 ↦ bs.getD (if i.val < e then a + i.val else b + (i.val - e)) 0)
    (fun i ↦ Auto.LeanVM.Ram.Decoder.vec40Of.c0.lam0.price bs e a b i + capture 4) (by norm_num)
    fun i ↦ by
      have := i.isLt
      rw [Auto.LeanVM.Ram.Decoder.vec40Of.c0.lam0.price_eq]
      split_ifs <;> bound_ops <;> link_norm <;> omega
  rw [Auto.LeanVM.Ram.Decoder.vec40Of.c0.price_eq, length_ofFnFrom]
  link_norm
  omega

/-- **Five cells read as a leanXMSS claim.** -/
theorem xmssOfClaimR_le (c : Node.Claim) :
    Auto.LeanVM.Ram.Decoder.xmssOfClaimR.c0.price c ≤ claimParse := by
  have := nodeCellBytes_le c
  have := vec40Of_le (Decoder.claimBytesArr c) (e := 20) (a := 20) (b := 0) (by norm_num) (by norm_num)
  have := vec40Of_le (Decoder.claimBytesArr c) (e := 40) (a := 40) (b := 0) (by norm_num) (by norm_num)
  rw [Auto.LeanVM.Ram.Decoder.xmssOfClaimR.c0.price_eq,
    Node.length_cellBytes]
  unfold claimParse
  link_norm
  omega

/-- **Five cells read as a leanSPHINCS claim.** -/
theorem sphincsOfClaimR_le (c : Node.Claim) :
    Auto.LeanVM.Ram.Decoder.sphincsOfClaimR.c0.price c ≤ claimParse := by
  have := nodeCellBytes_le c
  have := vec40Of_le (Decoder.claimBytesArr c) (e := 20) (a := 20) (b := 0) (by norm_num) (by norm_num)
  have := vec40Of_le (Decoder.claimBytesArr c) (e := 40) (a := 40) (b := 0) (by norm_num) (by norm_num)
  rw [Auto.LeanVM.Ram.Decoder.sphincsOfClaimR.c0.price_eq,
    Node.length_cellBytes]
  unfold claimParse
  link_norm
  omega

end

end LeanVM.Ram.Price.Dec
