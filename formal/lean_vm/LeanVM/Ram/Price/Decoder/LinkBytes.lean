module

public import LeanVM.Ram.Price.Decoder.LinkKit
public import LeanVM.Ram.Decoder.CompiledFlat
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# The decoder compiled: keys, messages and signatures as bytes

The prices of `Ram/Decoder/Bytes.lean`'s writers: `300` a byte (`bytesOnto_le`), `5400` a digest
(`digestsBytes_le`), then a claim's and each scheme's signature's.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Ram.Auto.LeanVM.Ram.Decoder LeanVM.Parameters
open LeanVM.CostMachine (Op)

@[expose] public section

/-! ## Primitives on two limbs -/

theorem op_and_le_128 {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) :
    op .bitwiseAnd a b ≤ word :=
  Price.op_le_word (Price.opPrice_le_four (o := .and) ha hb
    (by simp only [Op.eval]; exact Nat.lt_of_le_of_lt Nat.and_le_left ha))

theorem op_shr_le_128 {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) :
    op .shiftRight a b ≤ word :=
  Price.op_le_word (Price.opPrice_le_four (o := .shiftRight) ha hb
    (by simp only [Op.eval]; exact Nat.lt_of_le_of_lt (Nat.shiftRight_le a b) ha))

/-! ## A value's bytes -/

/-- **A value's `k` bytes**: `300` each. -/
theorem bytesOnto_le : ∀ (k n : ℕ) (tl : List UInt8), n < 2 ^ 128 → k < 2 ^ 64 →
    bytesOntoC.price k n tl ≤ 300 * k + 100
  | 0, n, tl, _, _ => by
    rw [bytesOntoC.price_eq]
    simp only [Nat.rec_zero]
    dl_ops; dl_omega
  | k + 1, n, tl, hn, hk => by
    have ih := bytesOnto_le k (n >>> 8) tl (Nat.lt_of_le_of_lt (Nat.shiftRight_le n 8) hn)
      (by omega)
    have h1 := op_and_le_128 hn (show 255 < 2 ^ 128 by norm_num)
    have h2 := op_shr_le_128 hn (show 8 < 2 ^ 128 by norm_num)
    rw [bytesOntoC.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    dl_ops; dl_omega

/-- **Digests from `i` on**: `5400` each, each value's closure at most `118`. -/
theorem digestsBytes_le {n : ℕ} (f : Fin n → HashSig.Digest) (pf : Fin n → ℕ)
    (hpf : ∀ j, pf j ≤ 118) (hn : n < 2 ^ 64) (tl : List UInt8) : ∀ k i, n - i = k → i ≤ n →
      digestsBytesFrom.c0.price f pf i tl ≤ 5400 * (n - i) + 100
  | 0, i, hk, hi => by
    obtain rfl : i = n := by omega
    rw [digestsBytesFrom.c0.price_eq]
    simp only [lt_irrefl, ↓reduceDIte]
    dl_ops; dl_omega
  | k + 1, i, hk, hi => by
    have ih := digestsBytes_le f pf hpf hn tl k (i + 1) (by omega) (by omega)
    have := hpf ⟨i, by omega⟩
    have hb := bytesOnto_le 16 (f ⟨i, by omega⟩).toNat (digestsBytesFrom f (i + 1) tl)
      (f ⟨i, by omega⟩).isLt (by norm_num)
    rw [digestsBytesFrom.c0.price_eq]
    simp only [show i < n by omega, ↓reduceDIte, show n - (i + 1) < n - i by omega, ↓reduceIte]
    dl_ops; dl_omega

/-- **A claim's two cells**: `32` bytes. -/
theorem cellPairBytes_le (a b : E) : cellPairBytesC.price a b ≤ 11500 := by
  have := bytesOnto_le 16 (Guest.B1.Sig.cellNat b) [] (Guest.B1.Sig.cellNat_lt b) (by norm_num)
  have := bytesOnto_le 16 (Guest.B1.Sig.cellNat a) (bytesOnto 16 (Guest.B1.Sig.cellNat b) [])
    (Guest.B1.Sig.cellNat_lt a) (by norm_num)
  have := cellNat_le a
  have := cellNat_le b
  rw [cellPairBytesC.price_eq]
  simp only [length_bytesOnto, List.length_nil]
  dl_omega

/-! ## Signatures -/

/-- **A leanXMSS signature**: its `97` digests and its leaf index. -/
theorem xmssSigBytes_le (σ : LeanXmss.SignatureFields) (tl : List UInt8) :
    xmssSigBytesC.price σ tl ≤ 540000 := by
  have hc : LeanXmss.chainCount = 64 := rfl
  have hh : LeanXmss.logLifetime = 32 := rfl
  have hl : LeanXmss.lifetime = 2 ^ 32 := rfl
  have b1 := digestsBytes_le σ.authenticationPath
    (fun a ↦ xmssSigBytesC.lam1.price σ a + capture 1)
    (fun j ↦ by rw [xmssSigBytesC.lam1.price_eq]; link_norm; omega) (by omega) tl _ 0 rfl
    (by omega)
  have b2 := digestsBytes_le σ.chainValues
    (fun a : LeanXmss.ChainIndex ↦ xmssSigBytesC.lam0.price σ a + capture 1)
    (fun j ↦ by rw [xmssSigBytesC.lam0.price_eq]; link_norm; omega) (by omega)
    (digestsBytesFrom σ.authenticationPath 0 tl) _ 0 rfl (by omega)
  have hr : σ.randomizer.toNat < 2 ^ 128 := σ.randomizer.isLt
  have hi := σ.leafIndex.isLt
  rw [xmssSigBytesC.price_eq]
  bound_by [bytesOnto_le]
  simp only [Nat.sub_zero] at b1 b2
  dl_omega

/-- **A FORS tree's opening**: its secret and its `10` siblings. -/
theorem forsOpeningBytes_le (o : Sphincs.ForsTreeOpening) (tl : List UInt8) :
    forsOpeningBytes.c0.price o tl ≤ 60000 := by
  have hh : Sphincs.forsTreeHeight = 10 := rfl
  have b := digestsBytes_le o.path
    (fun a ↦ forsOpeningBytes.c0.lam0.price o a + capture 1)
    (fun j ↦ by rw [forsOpeningBytes.c0.lam0.price_eq]; link_norm; omega) (by omega) tl _ 0 rfl
    (by omega)
  have hs : o.secret.toNat < 2 ^ 128 := o.secret.isLt
  rw [forsOpeningBytes.c0.price_eq]
  bound_by [bytesOnto_le]
  simp only [Nat.sub_zero] at b
  dl_omega

/-- **The FORS openings from `i` on**, each opening's closure at most `118`. -/
theorem forsBytes_le (f : Sphincs.ForsTreeIndex → Sphincs.ForsTreeOpening)
    (pf : Sphincs.ForsTreeIndex → ℕ) (hpf : ∀ j, pf j ≤ 118) (tl : List UInt8) :
    ∀ k i, Sphincs.forsTreeCount - i = k → i ≤ Sphincs.forsTreeCount →
      forsBytesFrom.c0.price f pf i tl ≤ 61000 * (Sphincs.forsTreeCount - i) + 100
  | 0, i, hk, hi => by
    have : Sphincs.forsTreeCount = 24 := rfl
    rw [forsBytesFrom.c0.price_eq]
    simp only [show ¬ i < Sphincs.forsTreeCount by omega, ↓reduceDIte]
    dl_ops; dl_omega
  | k + 1, i, hk, hi => by
    have : Sphincs.forsTreeCount = 24 := rfl
    have ih := forsBytes_le f pf hpf tl k (i + 1) (by omega) (by omega)
    have := hpf ⟨i, by omega⟩
    have := forsOpeningBytes_le (f ⟨i, by omega⟩) (forsBytesFrom f (i + 1) tl)
    rw [forsBytesFrom.c0.price_eq]
    simp only [show i < Sphincs.forsTreeCount by omega, ↓reduceDIte,
      show Sphincs.forsTreeCount - (i + 1) < Sphincs.forsTreeCount - i by omega, ↓reduceIte]
    dl_ops; dl_omega

/-- **A layer's signature**: its counter, its `64` chains' values and its path. -/
theorem layerBytes_le {layer : Sphincs.Layer} (s : Sphincs.LayerSignature layer)
    (tl : List UInt8) : layerBytes.c0.price s tl ≤ 410000 := by
  have hc : Sphincs.chainCount = 64 := rfl
  have hlh : ∀ l : Sphincs.Layer, Sphincs.layerHeight l ≤ 10 := by decide
  have := hlh layer
  have hlc : Sphincs.layerCount = 3 := rfl
  have hl := layer.isLt
  have hh : LeanVM.Ram.Auto.Sphincs.layerHeight.c0.price layer ≤ 76 := by
    rw [LeanVM.Ram.Auto.Sphincs.layerHeight.c0.price_eq]
    simp only [ite_self]
    dl_ops; dl_omega
  have b1 := digestsBytes_le s.authenticationPath
    (fun a ↦ layerBytes.c0.lam1.price s a + capture 2)
    (fun j ↦ by rw [layerBytes.c0.lam1.price_eq]; link_norm; omega) (by omega) tl _ 0 rfl
    (by omega)
  have b2 := digestsBytes_le s.chainValues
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
      layersBytesFrom.c0.price σ i tl ≤ 411000 * (Sphincs.layerCount - i) + 100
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

/-- **A leanSPHINCS signature**: its randomizer, its `24` FORS openings, its `3` layers. -/
theorem sphincsSigBytes_le (σ : Sphincs.SignatureFields) (tl : List UInt8) :
    sphincsSigBytesC.price σ tl ≤ 2710000 := by
  have hl := layersBytes_le σ tl _ 0 rfl (by decide)
  have hf := forsBytes_le σ.forsOpening
    (fun a ↦ sphincsSigBytesC.lam0.price σ a + capture 1)
    (fun j ↦ by rw [sphincsSigBytesC.lam0.price_eq]; link_norm; omega)
    (layersBytesFrom σ 0 tl) _ 0 rfl (by decide)
  have : Sphincs.forsTreeCount = 24 := rfl
  have : Sphincs.layerCount = 3 := rfl
  have hr : σ.randomizer.toNat < 2 ^ 128 := σ.randomizer.isLt
  rw [sphincsSigBytesC.price_eq]
  bound_by [bytesOnto_le]
  simp only [Nat.sub_zero] at hf hl
  dl_omega

end

end LeanVM.Ram.Price.Dec
