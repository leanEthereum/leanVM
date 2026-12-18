module

public import LeanVM.Guest.B1.Sig.Bytes
public import LeanVM.Ram.Lang.Flat.Encode
import Common.Codec
import Common.LeanXmss.Codec
public import Common.LeanSphincs.OverPermutation

/-!
# Signatures as bytes, as the decoder's program writes them

The program writes a value's bytes onto a tail with `bytesOnto k n` (the `k` low bytes of `n`,
little-endian), `beOnto k n` (the same, big-endian) and `digest20Onto n` (the `20` low bytes); a
leanSPHINCS signature is its bytes, cut or padded to its length. The equation `sphincsOfBytes_eq` is the compiler's rewrite
(`Ram/Decoder/Lib.lean`).
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Parameters LeanVM.Core LeanVM.Guest

@[expose] public section

/-! ## A value's bytes -/

/-- The `k` low bytes of `n`, little-endian, before `tl`. -/
def bytesOnto : ℕ → ℕ → List UInt8 → List UInt8
  | 0, _, tl => tl
  | k + 1, n, tl => UInt8.ofNat n :: bytesOnto k (n >>> 8) tl

theorem length_bytesOnto : ∀ (k n : ℕ) (tl : List UInt8),
    (bytesOnto k n tl).length = k + tl.length
  | 0, _, _ => by simp [bytesOnto]
  | k + 1, n, tl => by rw [bytesOnto, List.length_cons, length_bytesOnto k]; omega

/-- **`bytesOnto` writes `B1.Sig.leBytes`.** -/
theorem bytesOnto_eq_leBytes : ∀ (k n : ℕ) (tl : List UInt8),
    bytesOnto k n tl = B1.Sig.leBytes n k ++ tl
  | 0, _, _ => by simp [bytesOnto, B1.Sig.leBytes]
  | k + 1, n, tl => by
    have h1 : B1.Sig.leBytes n 1 = [UInt8.ofNat n] := by simp [B1.Sig.leBytes]
    rw [bytesOnto, bytesOnto_eq_leBytes k, Nat.add_comm k 1, ← B1.Sig.leBytes_append, h1,
      Nat.shiftRight_eq_div_pow, pow_one]
    rfl

/-- **`bytesOnto` writes a bit vector's little-endian bytes.** -/
theorem bytesOnto_eq (k : ℕ) (v : BitVec (8 * k)) (tl : List UInt8) :
    bytesOnto k v.toNat tl = HashSig.littleEndianBytes k v ++ tl := by
  rw [bytesOnto_eq_leBytes, B1.Sig.bytesLE_eq]

/-- `k` bytes of `n`, the most significant first, before `tl`. -/
def beOnto : ℕ → ℕ → List UInt8 → List UInt8
  | 0, _, tl => tl
  | k + 1, n, tl => beOnto k (n >>> 8) (UInt8.ofNat n :: tl)

theorem beOnto_eq : ∀ (k n : ℕ) (tl : List UInt8),
    beOnto k n tl = (B1.Sig.leBytes n k).reverse ++ tl
  | 0, _, _ => by simp [beOnto, B1.Sig.leBytes]
  | k + 1, n, tl => by
    have h1 : B1.Sig.leBytes n 1 = [UInt8.ofNat n] := by simp [B1.Sig.leBytes]
    rw [beOnto, beOnto_eq k, Nat.add_comm k 1, ← B1.Sig.leBytes_append, h1, List.reverse_append,
      Nat.shiftRight_eq_div_pow, pow_one]
    simp

theorem length_beOnto (k n : ℕ) (tl : List UInt8) : (beOnto k n tl).length = k + tl.length := by
  simp [beOnto_eq]

/-- The `20` low bytes of `n`, little-endian, before `tl`, written out: each byte off `n`
itself, no loop. -/
def digest20Onto (n : ℕ) (tl : List UInt8) : List UInt8 :=
  UInt8.ofNat n :: UInt8.ofNat (n >>> 8) :: UInt8.ofNat (n >>> 16) :: UInt8.ofNat (n >>> 24) ::
    UInt8.ofNat (n >>> 32) :: UInt8.ofNat (n >>> 40) :: UInt8.ofNat (n >>> 48) ::
    UInt8.ofNat (n >>> 56) :: UInt8.ofNat (n >>> 64) :: UInt8.ofNat (n >>> 72) ::
    UInt8.ofNat (n >>> 80) :: UInt8.ofNat (n >>> 88) :: UInt8.ofNat (n >>> 96) ::
    UInt8.ofNat (n >>> 104) :: UInt8.ofNat (n >>> 112) :: UInt8.ofNat (n >>> 120) ::
    UInt8.ofNat (n >>> 128) :: UInt8.ofNat (n >>> 136) :: UInt8.ofNat (n >>> 144) ::
    UInt8.ofNat (n >>> 152) :: tl

theorem digest20Onto_eq (n : ℕ) (tl : List UInt8) : digest20Onto n tl = bytesOnto 20 n tl := by
  simp only [digest20Onto, bytesOnto, ← Nat.shiftRight_add]

/-- A cell's bytes: its number's. -/
theorem bytesOnto_cell (a : E) (tl : List UInt8) :
    bytesOnto 16 (B1.Sig.cellNat a) tl = Value.Keccak.cellBytes a ++ tl := by
  rw [bytesOnto_eq_leBytes, B1.Sig.cellBytes_eq_leBytes]

/-- **A leanSPHINCS signature of its bytes**: them, cut or padded with zeros to its length. -/
theorem sphincsOfBytes_eq (bs : List UInt8) :
    Sphincs.Signature.ofBytes bs = ⟨⟨((bs ++ List.replicate Sphincs.signatureByteCount 0).take
      Sphincs.signatureByteCount).toArray, by simp⟩⟩ := by
  rw [Sphincs.Signature.ofBytes, Sphincs.Signature.mk.injEq]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn, Vector.getElem_mk, List.getElem_toArray, List.getElem_take,
    List.getD_eq_getElem?_getD]
  by_cases h : i < bs.length
  · rw [List.getElem_append_left h, List.getElem?_eq_getElem h, Option.getD_some]
  · rw [List.getElem_append_right (by omega), List.getElem_replicate, List.getElem?_eq_none (by omega),
      Option.getD_none]

/-- `40` bytes of `bs`: the first `e` from `a`, the rest from `b`. -/
def vec40Of (bs : Array UInt8) (e a b : ℕ) : Vector UInt8 40 :=
  Vector.ofFn fun i ↦ bs.getD (if i.val < e then a + i.val else b + (i.val - e)) 0

end

end LeanVM.Ram.Decoder
