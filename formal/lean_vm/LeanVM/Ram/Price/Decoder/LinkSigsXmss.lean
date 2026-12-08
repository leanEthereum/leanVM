module

public import LeanVM.Ram.Price.Decoder.LinkRead
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# Compiled prices: leanXMSS's signature off its frame

`xmssSigR` (`Guest/DecodeR/Main.lean`) reads `31` words of `main_loop2`'s frame, the exponents of
`29` of them off the lane table, each chain's start (two cells at the arm its group's word names,
`xmssStartsFrom_le`) and each level's sibling (two cells): **`xmssSig_le`**.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder
open LeanVM.Ram.Auto LeanVM.Ram.Auto.LeanVM.Guest.DecodeR
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Protocol.Verifier
open LeanVM.Ram.Lang (PrimitiveOperation)

@[expose] public section

/-- An 18-byte value's bits are fewer than `192`. -/
theorem valueOf_toNat_lt (a b : E) : (Guest.B1.Sig.valueOf a b).toNat < 2 ^ 192 :=
  lt_of_lt_of_le (Guest.B1.Sig.valueOf a b).isLt (Nat.pow_le_pow_right (by norm_num) (by norm_num))

@[simp] theorem length_xmssStartsFrom {κ : ℕ} (T : CellTabs) (d : Dict) (L : MemoryImage κ)
    (fo : Option K) (ws : Array E) : ∀ n i, (xmssStartsFrom T d L fo ws i n).length = n
  | 0, _ => rfl
  | n + 1, i => congrArg (· + 1) (length_xmssStartsFrom T d L fo ws n (i + 1))

/-- **Chains `i, i + 1, …`' starts** (`xmssStartsFrom`), `n` of them: each its group's word's arm,
two cells at that arm, their value. -/
theorem xmssStartsFrom_le {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ}
    {pdl₀ : K → ℕ} {cW cL : ℕ} (h : ReadOK d L dl₀ pdl₀ cW cL) (fo : Option K) {T : CellTabs}
    (hT : TabsSmall T) (ws : Array E) :
    ∀ n i, i + n ≤ 72 →
      Auto.LeanVM.Guest.DecodeR.xmssStartsFrom.c0.price T d L fo ws i n ≤ n * (2 * cW + 5000) + 100
  | 0, i, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.xmssStartsFrom.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, i, hn => by
    have := xmssStartsFrom_le h fo hT ws n (i + 1) (by omega)
    have := logGTR_le h (ws.getD (7 + i / 3) 0) (b := 64) (by omega)
    have hk := logGTR_lt d (ws.getD (7 + i / 3) 0) (b := 64) (by omega)
    have := siteAt_le hT.xmssStarts
      (k := 64 * (2 * i) + logGTR d (ws.getD (7 + i / 3) 0) 64) (by omega)
    have := siteAt_le hT.xmssStarts
      (k := 64 * (2 * i + 1) + logGTR d (ws.getD (7 + i / 3) 0) 64) (by omega)
    have := fwR_le h fo
      (siteAt_lt14 hT.xmssStarts (64 * (2 * i) + logGTR d (ws.getD (7 + i / 3) 0) 64))
    have := fwR_le h fo
      (siteAt_lt14 hT.xmssStarts (64 * (2 * i + 1) + logGTR d (ws.getD (7 + i / 3) 0) 64))
    rw [Auto.LeanVM.Guest.DecodeR.xmssStartsFrom.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    generalize fwR d L fo (siteAt T.xmssStarts
      (64 * (2 * i) + logGTR d (ws.getD (7 + i / 3) 0) 64)) = c0 at *
    generalize fwR d L fo (siteAt T.xmssStarts
      (64 * (2 * i + 1) + logGTR d (ws.getD (7 + i / 3) 0) 64)) = c1 at *
    have := cellNat_le c0
    have := cellNat_le c1
    value_ops c0, c1
    mask_op (Guest.B1.Sig.valueOf c0 c1).toNat, (valueOf_toNat_lt c0 c1), HashSig.digestBits
    bound_ops
    link_norm
    rw [Nat.succ_mul n]
    omega

/-- **The leaf index** (`xmssLeafR`): five windows' arms off the lane table, their number. -/
theorem xmssLeafR_le {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ}
    {pdl₀ : K → ℕ} {cW cL : ℕ} (h : ReadOK d L dl₀ pdl₀ cW cL) (ws : Array E) :
    Auto.LeanVM.Guest.DecodeR.xmssLeafR.c0.price d ws ≤ 4000 := by
  have := logGTR_le h (ws.getD 0 0) (b := 256) (by omega)
  have := logGTR_le h (ws.getD 1 0) (b := 256) (by omega)
  have := logGTR_le h (ws.getD 2 0) (b := 256) (by omega)
  have := logGTR_le h (ws.getD 3 0) (b := 256) (by omega)
  have := logGTR_le h (ws.getD 4 0) (b := 16) (by omega)
  have := logGTR_lt d (ws.getD 0 0) (b := 256) (by omega)
  have := logGTR_lt d (ws.getD 1 0) (b := 256) (by omega)
  have := logGTR_lt d (ws.getD 2 0) (b := 256) (by omega)
  have := logGTR_lt d (ws.getD 3 0) (b := 256) (by omega)
  have := logGTR_lt d (ws.getD 4 0) (b := 16) (by omega)
  have e1 : LeanXmss.logLifetime = 32 := rfl
  have e2 : LeanXmss.lifetime = 2 ^ 32 := rfl
  rw [Auto.LeanVM.Guest.DecodeR.xmssLeafR.c0.price_eq]
  simp only [e1, e2] at *
  generalize logGTR d (ws.getD 0 0) 256 = x0 at *
  generalize logGTR d (ws.getD 1 0) 256 = x1 at *
  generalize logGTR d (ws.getD 2 0) 256 = x2 at *
  generalize logGTR d (ws.getD 3 0) 256 = x3 at *
  generalize logGTR d (ws.getD 4 0) 16 = x4 at *
  bound_ops
  link_norm
  omega

variable {d : Dict} {κ : ℕ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {Dl : ℕ}

/-- **leanXMSS's signature off its frame**: `31` words, `72` chains' starts and `32` siblings,
two cells each. -/
theorem xmssSig_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T) (L : MemoryImage κ)
    (fo : Option K) : xmssSigRC.price T d L fo ≤ 900000 := by
  have e72 : LeanXmss.chainCount = 72 := rfl
  have e32 : LeanXmss.logLifetime = 32 := rfl
  have h72 : ∀ {α : Type} (f : Fin LeanXmss.chainCount → α) (c0 : Array HashSig.Digest),
      LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price f
        (fun i ↦ xmssSigRC.lam0.price c0 i + capture 1) 0 ≤
          LeanXmss.chainCount * (100 + Ext.step) + last := fun f c0 ↦
    Sharp.ofFnFrom_le_const (by decide) f _ fun i ↦ by
      rw [xmssSigRC.lam0.price_eq]
      mask_op 0, (by norm_num), HashSig.digestBits
      link_norm
      omega
  have h32 : ∀ {α : Type} (f : Fin LeanXmss.logLifetime → α) (c2 : Array E),
      LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price f
        (fun z ↦ xmssSigRC.lam1.price c2 z + capture 1) 0 ≤
          LeanXmss.logLifetime * (800 + Ext.step) + last := fun f c2 ↦
    Sharp.ofFnFrom_le_const (by decide) f _ fun z ↦ by
      have := z.isLt
      rw [xmssSigRC.lam1.price_eq]
      generalize c2.getD (2 * z.val) 0 = a0 at *
      generalize c2.getD (2 * z.val + 1) 0 = a1 at *
      have := cellNat_le a0
      have := cellNat_le a1
      value_ops a0, a1
      mask_op (Guest.B1.Sig.valueOf a0 a1).toNat, (valueOf_toNat_lt a0 a1), HashSig.digestBits
      bound_ops
      link_norm
      omega
  rw [xmssSigRC.price_eq, length_ofFnFrom, length_ofFnFrom]
  generalize (fwSitesFrom d L fo T.xmssWords 0 31).toArray = ws
  have := fwSitesFrom_le (h L) fo hT.xmssWords 31 0 (by omega)
  have := fwSitesFrom_le (h L) fo hT.xmssSibs 64 0 (by omega)
  have := xmssStartsFrom_le (h L) fo hT ws 72 0 (by omega)
  have := xmssLeafR_le (h L) ws
  bound_by [h72, h32]
  generalize ws.getD 5 0 = a0 at *
  generalize ws.getD 6 0 = a1 at *
  have := cellNat_le a0
  have := cellNat_le a1
  value_ops a0, a1
  mask_op (Guest.B1.Sig.valueOf a0 a1).toNat, (valueOf_toNat_lt a0 a1), HashSig.digestBits
  simp only [length_fwSitesFrom, length_xmssStartsFrom] at *
  link_norm
  omega

end

end LeanVM.Ram.Price.Dec
