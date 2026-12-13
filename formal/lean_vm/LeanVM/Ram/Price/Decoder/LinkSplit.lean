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
# Compiled prices: claims of cells, the raw signatures

A statement's claim of its five cells (`xmssOfClaimR_le`, `sphincsOfClaimR_le`, within
`claimParse`); a raw check's eight cells read as a claim (`xmssOfCells_le`, `sphincsOfCells_le`),
its signature's bytes: **`sigsXmss_le`**, **`sigsSphincs_le`**, a price a raw check.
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

theorem length_nodeCellBytes (c : Node.Claim) : (Node.cellBytes c).length = 80 := by
  rw [Node.cellBytes, length_flat_cells, Vector.length_toList]


/-! ## A statement's claim of its five cells -/

/-- **A statement's claim read off its five cells**: their bytes, then the key's and the message's
`36` each. -/
abbrev claimParse : ℕ := 350000

/-- `36` bytes of an array in four runs. -/
theorem vec36Runs_le (bs : Array UInt8) {e₁ e₂ e₃ a₀ a₁ a₂ a₃ : ℕ} (h₁ : e₁ ≤ 36) (h₂ : e₂ ≤ 36)
    (h₃ : e₃ ≤ 36) (b₀ : a₀ < 2 ^ 32) (b₁ : a₁ < 2 ^ 32) (b₂ : a₂ < 2 ^ 32) (b₃ : a₃ < 2 ^ 32) :
    Auto.LeanVM.Ram.Decoder.vec36Runs.c0.price bs e₁ e₂ e₃ a₀ a₁ a₂ a₃ ≤ 40000 := by
  have hf := ofFnFrom_zero_le (n := 36) (c := 400)
    (fun i : Fin 36 ↦ bs.getD (if i.val < e₁ then a₀ + i.val else if i.val < e₂ then
      a₁ + (i.val - e₁) else if i.val < e₃ then a₂ + (i.val - e₂) else a₃ + (i.val - e₃)) 0)
    (fun i ↦ Auto.LeanVM.Ram.Decoder.vec36Runs.c0.lam0.price bs e₁ e₂ e₃ a₀ a₁ a₂ a₃ i +
      capture 8) (by norm_num)
    fun i ↦ by
      have := i.isLt
      rw [Auto.LeanVM.Ram.Decoder.vec36Runs.c0.lam0.price_eq]
      split_ifs <;> bound_ops <;> link_norm <;> omega
  rw [Auto.LeanVM.Ram.Decoder.vec36Runs.c0.price_eq, length_ofFnFrom]
  link_norm
  omega

/-- **Five cells read as a leanXMSS claim.** -/
theorem xmssOfClaimR_le (c : Node.Claim) :
    Auto.LeanVM.Ram.Decoder.xmssOfClaimR.c0.price c ≤ claimParse := by
  have := nodeCellBytes_le c
  have := vec36Runs_le (Decoder.claimBytesArr c) (e₁ := 12) (e₂ := 14) (e₃ := 18) (a₀ := 20)
    (a₁ := 0) (a₂ := 68) (a₃ := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have := vec36Runs_le (Decoder.claimBytesArr c) (e₁ := 30) (e₂ := 32) (e₃ := 36) (a₀ := 34)
    (a₁ := 32) (a₂ := 64) (a₃ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [Auto.LeanVM.Ram.Decoder.xmssOfClaimR.c0.price_eq,
    length_nodeCellBytes]
  unfold claimParse
  link_norm
  omega

/-- **Five cells read as a leanSPHINCS claim.** -/
theorem sphincsOfClaimR_le (c : Node.Claim) :
    Auto.LeanVM.Ram.Decoder.sphincsOfClaimR.c0.price c ≤ claimParse := by
  have := nodeCellBytes_le c
  have := vec36Runs_le (Decoder.claimBytesArr c) (e₁ := 18) (e₂ := 30) (e₃ := 32) (a₀ := 2)
    (a₁ := 20) (a₂ := 0) (a₃ := 68) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have := vec36Runs_le (Decoder.claimBytesArr c) (e₁ := 36) (e₂ := 36) (e₃ := 36) (a₀ := 32)
    (a₁ := 0) (a₂ := 0) (a₃ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [Auto.LeanVM.Ram.Decoder.sphincsOfClaimR.c0.price_eq,
    length_nodeCellBytes]
  unfold claimParse
  link_norm
  omega

/-! ## A raw check's eight cells read as a claim -/

/-- `36` bytes of an array at two ranges. -/
theorem vec36Of_le (bs : Array UInt8) {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    Auto.LeanVM.Ram.Decoder.vec36Of.c0.price bs a b ≤ 25000 := by
  have hf := ofFnFrom_zero_le (n := 36) (c := 200)
    (fun i : Fin 36 ↦ bs.getD (if i.val < 18 then a + i.val else b + (i.val - 18)) 0)
    (fun i ↦ Auto.LeanVM.Ram.Decoder.vec36Of.c0.lam0.price bs a b i + capture 3) (by norm_num)
    fun i ↦ by
      have := i.isLt
      rw [Auto.LeanVM.Ram.Decoder.vec36Of.c0.lam0.price_eq]
      split_ifs <;> bound_ops <;> link_norm <;> omega
  rw [Auto.LeanVM.Ram.Decoder.vec36Of.c0.price_eq, length_ofFnFrom]
  link_norm
  omega

/-- **Eight cells read as a leanXMSS claim**: their bytes, two ranges of `36`. -/
theorem xmssOfCells_le {cells : List E} (hl : cells.length = 8) :
    Auto.LeanVM.Ram.Decoder.xmssOfCells.c0.price cells ≤ 320000 := by
  have := cellsBytes_le (cellLam_le Auto.LeanVM.Ram.Decoder.xmssOfCells.c0.lam0.price_eq) hl.le
  have := length_le cells (by omega)
  have := vec36Of_le (cells.flatMap fun c ↦ K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1)).toArray (a := 52) (b := 0) (by norm_num) (by norm_num)
  have := vec36Of_le (cells.flatMap fun c ↦ K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1)).toArray (a := 82) (b := 100) (by norm_num) (by norm_num)
  rw [Auto.LeanVM.Ram.Decoder.xmssOfCells.c0.price_eq]
  simp only [hl, le_refl, ↓reduceIte]
  bound_ops
  link_norm
  omega

/-- **Eight cells read as a leanSPHINCS claim**. -/
theorem sphincsOfCells_le {cells : List E} (hl : cells.length = 8) :
    Auto.LeanVM.Ram.Decoder.sphincsOfCells.c0.price cells ≤ 320000 := by
  have := cellsBytes_le (cellLam_le Auto.LeanVM.Ram.Decoder.xmssOfCells.c0.lam0.price_eq) hl.le
  have := length_le cells (by omega)
  have := vec36Of_le (cells.flatMap fun c ↦ K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1)).toArray (a := 0) (b := 52) (by norm_num) (by norm_num)
  have := vec36Of_le (cells.flatMap fun c ↦ K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1)).toArray (a := 80) (b := 98) (by norm_num) (by norm_num)
  rw [Auto.LeanVM.Ram.Decoder.sphincsOfCells.c0.price_eq]
  simp only [hl, le_refl, ↓reduceIte]
  bound_ops
  link_norm
  omega

/-! ## The raw signatures -/

/-- **The raw leanXMSS signatures**, each check of eight cells: its claim, its signature's bytes. -/
theorem sigsXmss_le (raws : List (List E × LeanXmss.SignatureFields)) (h : ∀ r ∈ raws, r.1.length = 8) :
    Auto.LeanVM.Guest.B1.Main.sigsXmss.c0.price raws ≤ raws.length * 700000 + 400 := by
  have hn : LeanXmss.signatureByteCount = 1894 := rfl
  have hm := map_le (fun r : List E × LeanXmss.SignatureFields ↦
      (Node.LeanXmssClaim.ofCells r.1, r.2.toSignature))
    (fun r ↦ Auto.LeanVM.Guest.B1.Main.sigsXmss.c0.lam0.price r + capture 0) (c := 650000) raws
    fun r hr ↦ by
      have := xmssOfCells_le (h r hr)
      have := xmssSigBytes_le r.2 []
      rw [Auto.LeanVM.Guest.B1.Main.sigsXmss.c0.lam0.price_eq]
      simp only [length_xmssSigBytes, hn] at *
      link_norm
      omega
  rw [Auto.LeanVM.Guest.B1.Main.sigsXmss.c0.price_eq]
  rw [loop_eq, Nat.mul_add] at hm
  link_norm
  omega

/-- **The raw leanSPHINCS signatures**, each check of eight cells: its claim. -/
theorem sigsSphincs_le (raws : List (List E × Sphincs.Signature)) (h : ∀ r ∈ raws, r.1.length = 8) :
    Auto.LeanVM.Guest.B1.Main.sigsSphincs.c0.price raws ≤ raws.length * 400000 + 400 := by
  have hm := map_le (fun r : List E × Sphincs.Signature ↦ (Node.LeanSphincsClaim.ofCells r.1, r.2))
    (fun r ↦ Auto.LeanVM.Guest.B1.Main.sigsSphincs.c0.lam0.price r + capture 0) (c := 350000) raws
    fun r hr ↦ by
      have := sphincsOfCells_le (h r hr)
      rw [Auto.LeanVM.Guest.B1.Main.sigsSphincs.c0.lam0.price_eq]
      link_norm
      omega
  rw [Auto.LeanVM.Guest.B1.Main.sigsSphincs.c0.price_eq]
  rw [loop_eq, Nat.mul_add] at hm
  link_norm
  omega

end

end LeanVM.Ram.Price.Dec
