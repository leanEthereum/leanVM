module

public import LeanVM.Ram.Decoder.CompiledEntry
public import LeanVM.Ram.Price.Kit
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Decoder.LinkBytes
import LeanVM.Ram.Price.Decoder.LinkRead
import LeanVM.Ram.Price.Decoder.LinkSigsXmss
import LeanVM.Ram.Price.Decoder.LinkWalk
import LeanVM.Ram.Price.Extractor.LinkKit
import LeanVM.Ram.Price.Extractor.LinkAsmBytes
import LeanVM.Ram.Price.Extractor.LinkAsmSponge
import LeanVM.Ram.Price.Extractor.LinkAsmRunner

/-!
# Compiled prices: the raw signatures

A raw check's eight cells read as a claim (`xmssOfCells_le`, `sphincsOfCells_le`), its signature's
bytes: **`sigsXmss_le`**, **`sigsSphincs_le`**, a price a raw check.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-! ## The cells read as a claim -/

theorem length_eToBytes (x : E) : x.toBytes.length = 16 := rfl

theorem length_flatMap_eToBytes (cells : List E) : (cells.flatMap E.toBytes).length = 16 * cells.length := by
  induction cells with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, List.length_append, ih, length_eToBytes, List.length_cons]; ring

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

/-- Eight cells' `128` bytes. -/
theorem cellsBytes_le {cells : List E} (hl : cells.length = 8) :
    closure 0 + List.map.c0.price E.toBytes
        (fun x ↦ Auto.LeanVM.Ram.Decoder.xmssOfCells.c0.lam0.price x + capture 0) cells + call 2 +
      List.flatten.c0.price (cells.map E.toBytes) + call 1 +
      arrOfList (cells.flatMap E.toBytes).length ≤ 260000 := by
  have hm := map_le E.toBytes (fun x ↦ Auto.LeanVM.Ram.Decoder.xmssOfCells.c0.lam0.price x + capture 0)
    (c := 20100) cells fun x _ ↦ by
      have := eToBytes_price_le x
      rw [Auto.LeanVM.Ram.Decoder.xmssOfCells.c0.lam0.price_eq]
      link_norm
      omega
  have hf := flatten_le (cells.map E.toBytes)
  rw [← List.flatMap_def, length_flatMap_eToBytes] at hf
  rw [length_flatMap_eToBytes]
  simp only [List.length_map, hl] at hm hf ⊢
  link_norm
  omega

/-- **Eight cells read as a leanXMSS claim**: their bytes, two ranges of `36`. -/
theorem xmssOfCells_le {cells : List E} (hl : cells.length = 8) :
    Auto.LeanVM.Ram.Decoder.xmssOfCells.c0.price cells ≤ 320000 := by
  have := cellsBytes_le hl
  have := length_le cells (by omega)
  have := vec36Of_le (cells.flatMap E.toBytes).toArray (a := 52) (b := 0) (by norm_num) (by norm_num)
  have := vec36Of_le (cells.flatMap E.toBytes).toArray (a := 82) (b := 100) (by norm_num) (by norm_num)
  rw [Auto.LeanVM.Ram.Decoder.xmssOfCells.c0.price_eq]
  simp only [hl, le_refl, ↓reduceIte]
  bound_ops
  link_norm
  omega

/-- **Eight cells read as a leanSPHINCS claim**. -/
theorem sphincsOfCells_le {cells : List E} (hl : cells.length = 8) :
    Auto.LeanVM.Ram.Decoder.sphincsOfCells.c0.price cells ≤ 320000 := by
  have := cellsBytes_le hl
  have := length_le cells (by omega)
  have := vec36Of_le (cells.flatMap E.toBytes).toArray (a := 0) (b := 52) (by norm_num) (by norm_num)
  have := vec36Of_le (cells.flatMap E.toBytes).toArray (a := 80) (b := 98) (by norm_num) (by norm_num)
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
