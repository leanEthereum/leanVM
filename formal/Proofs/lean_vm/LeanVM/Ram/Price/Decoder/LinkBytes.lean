module

public import LeanVM.Ram.Price.Decoder.LinkKit
public import LeanVM.Ram.Decoder.CompiledSigs
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# The decoder compiled: keys, messages and signatures as bytes

The prices of `Ram/Decoder/Bytes.lean`'s writers: `300` a byte (`bytesOnto_le`), `1700` a value's
`20` bytes (`digest20Onto_le`).
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Ram.Auto.LeanVM.Ram.Decoder LeanVM.Parameters
open LeanVM.CostMachine (Op)

@[expose] public section

/-! ## Primitives on three limbs -/

theorem limbs_le_three {x : ℕ} (h : x < 2 ^ 192) : LeanVM.CostMachine.limbs x ≤ 3 :=
  (LeanVM.Ram.Lang.limbs_le_iff (L := 3) (by omega)).2 h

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
  Nat.lt_of_lt_of_le d.isLt (Nat.pow_le_pow_right (by omega) (by native_decide))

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

/-- **A value's `k` bytes, big-endian** (`beOnto`, the leaf index's): `300` each. -/
theorem beOnto_le : ∀ (k n : ℕ) (tl : List UInt8), n < 2 ^ 192 → k < 2 ^ 64 →
    Auto.LeanVM.Ram.Decoder.beOnto.c0.price k n tl ≤ 300 * k + 100
  | 0, n, tl, _, _ => by
    rw [Auto.LeanVM.Ram.Decoder.beOnto.c0.price_eq]
    simp only [Nat.rec_zero]
    dl_ops; dl_omega
  | k + 1, n, tl, hn, hk => by
    have ih := beOnto_le k (n >>> 8) (UInt8.ofNat n :: tl)
      (Nat.lt_of_le_of_lt (Nat.shiftRight_le n 8) hn) (by omega)
    have h1 := op_and_le_192 hn (show 255 < 2 ^ 192 by norm_num)
    have h2 := op_shr_le_192 hn (show 8 < 2 ^ 192 by norm_num)
    rw [Auto.LeanVM.Ram.Decoder.beOnto.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    dl_ops; dl_omega

theorem op_and255_shr_le {n : ℕ} (k : ℕ) (hn : n < 2 ^ 192) :
    op .bitwiseAnd (n >>> k) 255 ≤ word :=
  op_and_le_192 (Nat.lt_of_le_of_lt (Nat.shiftRight_le n k) hn) (by norm_num)

theorem op_shr_k_le {n k : ℕ} (hn : n < 2 ^ 192) (hk : k < 2 ^ 192) : op .shiftRight n k ≤ word :=
  op_shr_le_192 hn hk

/-- **A digest's `20` bytes, written out**. -/
theorem digest20Onto_le {n : ℕ} (hn : n < 2 ^ 192) (tl : List UInt8) :
    digest20Onto.c0.price n tl ≤ 1700 := by
  have := op_and_le_192 hn (show 255 < 2 ^ 192 by norm_num)
  rw [digest20Onto.c0.price_eq]
  bound_by [op_and255_shr_le, op_shr_k_le]
  link_norm
  omega

end

end LeanVM.Ram.Price.Dec
