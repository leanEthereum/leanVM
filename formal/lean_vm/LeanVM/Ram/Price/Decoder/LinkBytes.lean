module

public import LeanVM.Ram.Price.Decoder.LinkKit
public import LeanVM.Ram.Decoder.CompiledFlat
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# The decoder compiled: keys, messages and signatures as bytes

The prices of `Ram/Decoder/Bytes.lean`'s writers: `300` a byte (`bytesOnto_le`), `6000` an 18-byte value
(`digestsBytes_le`), then a claim's and each scheme's signature's.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Ram.Auto.LeanVM.Ram.Decoder LeanVM.Parameters
open LeanVM.CostMachine (Op)

@[expose] public section

/-! ## A value's bytes -/

/-- **A value's `k` bytes**: `300` each. -/
theorem bytesOnto_le : ∀ (k n : ℕ) (tl : List UInt8), n < 2 ^ 192 → k < 2 ^ 64 →
    bytesOntoC.price k n tl ≤ 300 * k + 100
  | 0, n, tl, _, _ => by
    rw [bytesOntoC.price_eq]
    simp only [Nat.rec_zero]
    dl_ops; dl_omega
  | k + 1, n, tl, hn, hk => by
    have ih := bytesOnto_le k (n >>> 8) tl (Nat.lt_of_le_of_lt (Nat.shiftRight_le n 8) hn)
      (by omega)
    have h1 := op_and_le_192 hn (show 255 < 2 ^ 192 by norm_num)
    have h2 := op_shr_le_192 hn (show 8 < 2 ^ 192 by norm_num)
    rw [bytesOntoC.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    dl_ops; dl_omega

/-- **18-byte values from `i` on**: `6000` each, each value's closure at most `118`. -/
theorem digestsBytes_le {n w : ℕ} (hw : w ≤ 144) (f : Fin n → BitVec w) (pf : Fin n → ℕ)
    (hpf : ∀ j, pf j ≤ 118) (hn : n < 2 ^ 64) (tl : List UInt8) : ∀ k i, n - i = k → i ≤ n →
      digestsBytesFrom.c0.price f pf i tl ≤ 6000 * (n - i) + 100
  | 0, i, hk, hi => by
    obtain rfl : i = n := by omega
    rw [digestsBytesFrom.c0.price_eq]
    simp only [lt_irrefl, ↓reduceDIte]
    dl_ops; dl_omega
  | k + 1, i, hk, hi => by
    have ih := digestsBytes_le hw f pf hpf hn tl k (i + 1) (by omega) (by omega)
    have := hpf ⟨i, by omega⟩
    have hb := bytesOnto_le 18 (f ⟨i, by omega⟩).toNat (digestsBytesFrom f (i + 1) tl)
      (lt_of_lt_of_le (f ⟨i, by omega⟩).isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))
      (by norm_num)
    rw [digestsBytesFrom.c0.price_eq]
    simp only [show i < n by omega, ↓reduceDIte, show n - (i + 1) < n - i by omega, ↓reduceIte]
    dl_ops; dl_omega

theorem cellNat_lt192 (a : E) : Guest.B1.Sig.cellNat a < 2 ^ 192 :=
  lt_of_lt_of_le (Guest.B1.Sig.cellNat_lt a) (Nat.pow_le_pow_right (by norm_num) (by norm_num))

/-- **A claim's two cells**: `32` bytes. -/
theorem cellPairBytes_le (a b : E) : cellPairBytesC.price a b ≤ 11500 := by
  have := bytesOnto_le 16 (Guest.B1.Sig.cellNat b) [] (cellNat_lt192 b) (by norm_num)
  have := bytesOnto_le 16 (Guest.B1.Sig.cellNat a) (bytesOnto 16 (Guest.B1.Sig.cellNat b) [])
    (cellNat_lt192 a) (by norm_num)
  have := cellNat_le a
  have := cellNat_le b
  rw [cellPairBytesC.price_eq]
  simp only [length_bytesOnto, List.length_nil]
  dl_omega

/-- **An 18-byte value of two cells**: `18` bytes. -/
theorem valueBytesOnto_le (a b : E) (tl : List UInt8) : valueBytesOntoC.price a b tl ≤ 7500 := by
  have := bytesOnto_le 2 (Guest.B1.Sig.cellNat b) tl (cellNat_lt192 b) (by norm_num)
  have := bytesOnto_le 16 (Guest.B1.Sig.cellNat a) (bytesOnto 2 (Guest.B1.Sig.cellNat b) tl)
    (cellNat_lt192 a) (by norm_num)
  have := cellNat_le a
  have := cellNat_le b
  rw [valueBytesOntoC.price_eq]
  dl_omega

/-- **A key's two values**: `36` bytes. -/
theorem keyBytes_le (a b c d : E) : keyBytesC.price a b c d ≤ 16500 := by
  have := valueBytesOnto_le c d []
  have := valueBytesOnto_le a b (valueBytesOnto c d [])
  have hl : (valueBytesOnto a b (valueBytesOnto c d [])).length = 36 := by
    simp [valueBytesOnto, length_bytesOnto]
  rw [keyBytesC.price_eq, hl]
  dl_omega

/-! ## Signatures -/

/-- **A leanXMSS signature**: its `105` digests and its leaf index. -/
theorem xmssSigBytes_le (σ : LeanXmss.SignatureFields) (tl : List UInt8) :
    xmssSigBytesC.price σ tl ≤ 640000 := by
  have hc : LeanXmss.chainCount = 72 := rfl
  have hh : LeanXmss.logLifetime = 32 := rfl
  have hl : LeanXmss.lifetime = 2 ^ 32 := rfl
  have b1 := digestsBytes_le (by decide) σ.authenticationPath
    (fun a ↦ xmssSigBytesC.lam1.price σ a + capture 1)
    (fun j ↦ by rw [xmssSigBytesC.lam1.price_eq]; link_norm; omega) (by omega) tl _ 0 rfl
    (by omega)
  have b2 := digestsBytes_le (by decide) σ.chainValues
    (fun a : LeanXmss.ChainIndex ↦ xmssSigBytesC.lam0.price σ a + capture 1)
    (fun j ↦ by rw [xmssSigBytesC.lam0.price_eq]; link_norm; omega) (by omega)
    (digestsBytesFrom σ.authenticationPath 0 tl) _ 0 rfl (by omega)
  have hr : σ.randomizer.toNat < 2 ^ 192 :=
    lt_of_lt_of_le σ.randomizer.isLt (Nat.pow_le_pow_right (by norm_num) (by decide))
  have hi := σ.leafIndex.isLt
  rw [xmssSigBytesC.price_eq]
  bound_by [bytesOnto_le]
  simp only [Nat.sub_zero] at b1 b2
  dl_omega

/-- **A FORS tree's opening**: its secret and its `10` siblings. -/
theorem forsOpeningBytes_le (o : Sphincs.ForsTreeOpening) (tl : List UInt8) :
    forsOpeningBytes.c0.price o tl ≤ 67000 := by
  have hh : Sphincs.forsTreeHeight = 10 := rfl
  have b := digestsBytes_le (by decide) o.path
    (fun a ↦ forsOpeningBytes.c0.lam0.price o a + capture 1)
    (fun j ↦ by rw [forsOpeningBytes.c0.lam0.price_eq]; link_norm; omega) (by omega) tl _ 0 rfl
    (by omega)
  have hs : o.secret.toNat < 2 ^ 192 :=
    lt_of_lt_of_le o.secret.isLt (Nat.pow_le_pow_right (by norm_num) (by decide))
  rw [forsOpeningBytes.c0.price_eq]
  bound_by [bytesOnto_le]
  simp only [Nat.sub_zero] at b
  dl_omega

/-- **The FORS openings from `i` on**, each opening's closure at most `118`. -/
theorem forsBytes_le (f : Sphincs.ForsTreeIndex → Sphincs.ForsTreeOpening)
    (pf : Sphincs.ForsTreeIndex → ℕ) (hpf : ∀ j, pf j ≤ 118) (tl : List UInt8) :
    ∀ k i, Sphincs.forsTreeCount - i = k → i ≤ Sphincs.forsTreeCount →
      forsBytesFrom.c0.price f pf i tl ≤ 68000 * (Sphincs.forsTreeCount - i) + 100
  | 0, i, hk, hi => by
    have : Sphincs.forsTreeCount = 28 := rfl
    rw [forsBytesFrom.c0.price_eq]
    simp only [show ¬ i < Sphincs.forsTreeCount by omega, ↓reduceDIte]
    dl_ops; dl_omega
  | k + 1, i, hk, hi => by
    have : Sphincs.forsTreeCount = 28 := rfl
    have ih := forsBytes_le f pf hpf tl k (i + 1) (by omega) (by omega)
    have := hpf ⟨i, by omega⟩
    have := forsOpeningBytes_le (f ⟨i, by omega⟩) (forsBytesFrom f (i + 1) tl)
    rw [forsBytesFrom.c0.price_eq]
    simp only [show i < Sphincs.forsTreeCount by omega, ↓reduceDIte,
      show Sphincs.forsTreeCount - (i + 1) < Sphincs.forsTreeCount - i by omega, ↓reduceIte]
    dl_ops; dl_omega

/-- **A layer's signature**: its counter, its `72` chains' values and its path. -/
theorem layerBytes_le {layer : Sphincs.Layer} (s : Sphincs.LayerSignature layer)
    (tl : List UInt8) : layerBytes.c0.price s tl ≤ 500000 := by
  have hc : Sphincs.chainCount = 72 := rfl
  have hlh : ∀ l : Sphincs.Layer, Sphincs.layerHeight l ≤ 10 := by decide
  have := hlh layer
  have hlc : Sphincs.layerCount = 3 := rfl
  have hl := layer.isLt
  have hh : LeanVM.Ram.Auto.Sphincs.layerHeight.c0.price layer ≤ 76 := by
    rw [LeanVM.Ram.Auto.Sphincs.layerHeight.c0.price_eq]
    simp only [ite_self]
    dl_ops; dl_omega
  have b1 := digestsBytes_le (by decide) s.authenticationPath
    (fun a ↦ layerBytes.c0.lam1.price s a + capture 2)
    (fun j ↦ by rw [layerBytes.c0.lam1.price_eq]; link_norm; omega) (by omega) tl _ 0 rfl
    (by omega)
  have b2 := digestsBytes_le (by decide) s.chainValues
    (fun a : Sphincs.ChainIndex ↦ layerBytes.c0.lam0.price s a + capture 2)
    (fun j ↦ by rw [layerBytes.c0.lam0.price_eq]; link_norm; omega) (by omega)
    (digestsBytesFrom s.authenticationPath 0 tl) _ 0 rfl (by omega)
  have hn : s.counter.toNat < 2 ^ 32 := s.counter.isLt
  rw [layerBytes.c0.price_eq, be4Onto.c0.price_eq]
  simp only [Nat.sub_zero] at b1 b2
  dl_ops; dl_omega

/-- **A leanSPHINCS signature's layers from `i` on.** -/
theorem layersBytes_le (σ : Sphincs.SignatureFields) (tl : List UInt8) :
    ∀ k i, Sphincs.layerCount - i = k → i ≤ Sphincs.layerCount →
      layersBytesFrom.c0.price σ i tl ≤ 501000 * (Sphincs.layerCount - i) + 100
  | 0, i, hk, hi => by
    have : Sphincs.layerCount = 3 := rfl
    rw [layersBytesFrom.c0.price_eq]
    simp only [show ¬ i < Sphincs.layerCount by omega, ↓reduceDIte]
    dl_ops; dl_omega
  | k + 1, i, hk, hi => by
    have : Sphincs.layerCount = 3 := rfl
    have ih := layersBytes_le σ tl k (i + 1) (by omega) (by omega)
    have := layerBytes_le (σ.layers ⟨i, by omega⟩) (layersBytesFrom σ (i + 1) tl)
    rw [layersBytesFrom.c0.price_eq]
    simp only [show i < Sphincs.layerCount by omega, ↓reduceDIte,
      show Sphincs.layerCount - (i + 1) < Sphincs.layerCount - i by omega, ↓reduceIte,
      layerAtC.price_eq]
    dl_ops; dl_omega

/-- **A leanSPHINCS signature**: its randomizer, its `28` FORS openings, its `3` layers. -/
theorem sphincsSigBytes_le (σ : Sphincs.SignatureFields) (tl : List UInt8) :
    sphincsSigBytesC.price σ tl ≤ 3420000 := by
  have hl := layersBytes_le σ tl _ 0 rfl (by decide)
  have hf := forsBytes_le σ.forsOpening
    (fun a ↦ sphincsSigBytesC.lam0.price σ a + capture 1)
    (fun j ↦ by rw [sphincsSigBytesC.lam0.price_eq]; link_norm; omega)
    (layersBytesFrom σ 0 tl) _ 0 rfl (by decide)
  have : Sphincs.forsTreeCount = 28 := rfl
  have : Sphincs.layerCount = 3 := rfl
  have hr : σ.randomizer.toNat < 2 ^ 192 :=
    lt_of_lt_of_le σ.randomizer.isLt (Nat.pow_le_pow_right (by norm_num) (by decide))
  rw [sphincsSigBytesC.price_eq]
  bound_by [bytesOnto_le]
  simp only [Nat.sub_zero] at hf hl
  dl_omega

end

end LeanVM.Ram.Price.Dec
