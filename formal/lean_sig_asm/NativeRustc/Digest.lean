module

public import NativeRustc.Bytes
public import Mathlib.Tactic.Linarith

/-!
# Digests as bytes

A statement digest (`HashSig.Digest`, 144 bits) is held by the Rust code as its 18 little-endian
bytes, `le18` (`littleEndianBytes 18` on `Digest`; `le18_inj`, `leNat_le18`); the bytes of a
little-endian number (`leNat_append`, `leNat_lt`, `leNat_div_mod`).
-/

@[expose] public section

namespace NativeRustc

open HashSig LeanVM.Protocol.KeccakHash Native Native.Keccak

/-- A digest's 18 bytes, little-endian: the `[u8; 18]` the Rust code holds it as. -/
def le18 (d : Digest) : List UInt8 := littleEndianBytes 18 d

theorem length_le18 (d : Digest) : (le18 d).length = 18 := by
  simp [le18, littleEndianBytes]

/-- The number of a digest's bytes is the digest. -/
theorem leNat_le18 (d : Digest) : leNat (le18 d) = d.toNat := leNat_littleEndianBytes 18 d

/-- `le18` is injective. -/
theorem le18_inj {d d' : Digest} : le18 d = le18 d' ↔ d = d' := littleEndianBytes_inj

/-! ## Little-endian numbers -/

theorem leNat_cons (x : UInt8) (b : List UInt8) : leNat (x :: b) = x.toNat + 256 * leNat b := rfl

/-- The number of an append. -/
theorem leNat_append (a b : List UInt8) : leNat (a ++ b) = leNat a + 256 ^ a.length * leNat b := by
  induction a with
  | nil => simp [leNat]
  | cons x a ih =>
    rw [List.cons_append, leNat_cons, leNat_cons, ih, List.length_cons, pow_succ]
    ring

/-- A number of `n` bytes is below `256^n`. -/
theorem leNat_lt (b : List UInt8) : leNat b < 256 ^ b.length := by
  induction b with
  | nil => simp [leNat]
  | cons x b ih =>
    rw [leNat_cons, List.length_cons, pow_succ]
    have : x.toNat < 256 := x.toNat_lt
    nlinarith

/-- **Byte `k` of a little-endian number** is the `k`-th byte. -/
theorem leNat_div_mod (b : List UInt8) {k : Nat} (hk : k < b.length) :
    leNat b / 256 ^ k % 256 = b[k].toNat := by
  induction b generalizing k with
  | nil => simp at hk
  | cons x b ih =>
    have hx : x.toNat < 256 := x.toNat_lt
    cases k with
    | zero => simp [leNat_cons]
    | succ k =>
      rw [leNat_cons, pow_succ', ← Nat.div_div_eq_div_mul,
        show (x.toNat + 256 * leNat b) / 256 = leNat b by omega, List.getElem_cons_succ]
      exact ih (by simpa using hk)

/-- Digests' bytes, concatenated, are `digestsPayload`. -/
theorem flatten_ofFn {n : Nat} (f : Fin n → Digest) :
    (List.ofFn fun i ↦ le18 (f i)).flatten = digestsPayload f := by
  show _ = List.flatten (List.map le18 (List.ofFn f))
  rw [List.map_ofFn]
  rfl

end NativeRustc
