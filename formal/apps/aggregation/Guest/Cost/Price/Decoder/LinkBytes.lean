module

public import Guest.Cost.Price.Decoder.LinkKit
public import Guest.Cost.Decoder.CompiledFlat
import Zkvm.Cost.Price.Extractor.LinkKit

/-!
# The decoder compiled: keys, messages and signatures as bytes

The prices of `Cost/Decoder/Bytes.lean`'s writers: `300` a byte (`bytesOnto_le`), `2000` a digest
(`digestsBytes_le`), then a leanXMSS signature's.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram Cost.Ram LeanVM.Ram.Price Cost.Ram.Price LeanVM.Ram.Price.Ext Cost.Ram.Price.Ext LeanVM.Ram.Decoder Cost.Ram.Auto
open Cost.Ram.Auto.LeanVM.Ram.Decoder LeanVM.Parameters
open Cost.Machine (Op)

@[expose] public section

/-! ## Primitives on three limbs -/

theorem limbs_le_three {x : ℕ} (h : x < 2 ^ 192) : Cost.Machine.limbs x ≤ 3 :=
  (Cost.Ram.Lang.limbs_le_iff (L := 3) (by omega)).2 h

theorem op_and_le_192 {a b : ℕ} (ha : a < 2 ^ 192) (hb : b < 2 ^ 192) :
    op .bitwiseAnd a b ≤ word := by
  have := limbs_le_three ha
  have := limbs_le_three hb
  have := limbs_le_three (Nat.lt_of_le_of_lt (Nat.and_le_left (n := a) (m := b)) ha)
  apply Price.op_le_word
  simp only [opBody, Op.price, Op.eval]
  omega

theorem op_shr_le_192 {a b : ℕ} (ha : a < 2 ^ 192) (hb : b < 2 ^ 192) :
    op .shiftRight a b ≤ word := by
  have := limbs_le_three ha
  have := limbs_le_three hb
  have := limbs_le_three (Nat.lt_of_le_of_lt (Nat.shiftRight_le a b) ha)
  apply Price.op_le_word
  simp only [opBody, Op.price, Op.eval]
  omega

/-- A digest is below `2^192`. -/
theorem digest_lt (d : HashSig.Digest) : d.toNat < 2 ^ 192 :=
  Nat.lt_of_lt_of_le d.isLt (Nat.pow_le_pow_right (by omega) (by decide))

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

theorem op_and255_shr_le {n : ℕ} (k : ℕ) (hn : n < 2 ^ 192) :
    op .bitwiseAnd (n >>> k) 255 ≤ word :=
  op_and_le_192 (Nat.lt_of_le_of_lt (Nat.shiftRight_le n k) hn) (by norm_num)

theorem op_shr_k_le {n k : ℕ} (hn : n < 2 ^ 192) (hk : k < 2 ^ 192) : op .shiftRight n k ≤ word :=
  op_shr_le_192 hn hk

/-- **A digest's `18` bytes, written out**. -/
theorem digest18Onto_le {n : ℕ} (hn : n < 2 ^ 192) (tl : List UInt8) :
    digest18Onto.c0.price n tl ≤ 1500 := by
  have := op_and_le_192 hn (show 255 < 2 ^ 192 by norm_num)
  rw [digest18Onto.c0.price_eq]
  bound_by [op_and255_shr_le, op_shr_k_le]
  link_norm
  omega

/-- **Digests from `i` on**: `2000` each, each value's closure at most `118`. -/
theorem digestsBytes_le {n : ℕ} (f : Fin n → HashSig.Digest) (pf : Fin n → ℕ)
    (hpf : ∀ j, pf j ≤ 118) (hn : n < 2 ^ 64) (tl : List UInt8) : ∀ k i, n - i = k → i ≤ n →
      digestsBytesFrom.c0.price f pf i tl ≤ 2000 * (n - i) + 100
  | 0, i, hk, hi => by
    obtain rfl : i = n := by omega
    rw [digestsBytesFrom.c0.price_eq]
    simp only [lt_irrefl, ↓reduceDIte]
    dl_ops; dl_omega
  | k + 1, i, hk, hi => by
    have ih := digestsBytes_le f pf hpf hn tl k (i + 1) (by omega) (by omega)
    have := hpf ⟨i, by omega⟩
    have hb := digest18Onto_le (digest_lt (f ⟨i, by omega⟩)) (digestsBytesFrom f (i + 1) tl)
    rw [digestsBytesFrom.c0.price_eq]
    simp only [show i < n by omega, ↓reduceDIte, show n - (i + 1) < n - i by omega, ↓reduceIte]
    dl_ops; dl_omega

/-! ## Signatures -/

/-- **A leanXMSS signature**: its `105` digests and its leaf index. -/
theorem xmssSigBytes_le (σ : LeanXmss.SignatureFields) (tl : List UInt8) :
    xmssSigBytesC.price σ tl ≤ 250000 := by
  have hc : LeanXmss.chainCount = 72 := rfl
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
  have hr := digest_lt σ.randomizer
  have hi := σ.leafIndex.isLt
  rw [xmssSigBytesC.price_eq]
  bound_by [bytesOnto_le, digest18Onto_le]
  simp only [Nat.sub_zero] at b1 b2
  dl_omega

end

end LeanVM.Ram.Price.Dec
