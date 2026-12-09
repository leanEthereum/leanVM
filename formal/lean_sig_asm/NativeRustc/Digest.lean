module

public import NativeRustc.Bytes
public import Mathlib.Tactic.Linarith

/-!
# Digests as bytes

A statement digest (`HashSig.Digest`, 144 bits) is held by the Rust code as its 18 little-endian
bytes, `le18` (`littleEndianBytes 18` on `Digest`; `le18_inj`, `leNat_le18`); the bytes of a
little-endian number (`leNat_append`, `leNat_take`, `leNat_drop`, `leNat_lt`, `leNat_div_mod`,
`littleEndianBytes_ofLeNat`); `Truncate_18` of a hash output is its first 18 bytes
(`le18_truncateHash`).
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

/-- The number of the first `m` bytes: the number modulo `256^m`. -/
theorem leNat_take (b : List UInt8) (m : Nat) : leNat (b.take m) = leNat b % 256 ^ m := by
  by_cases hm : m ≤ b.length
  · have hl : (b.take m).length = m := by simp [hm]
    conv_rhs => rw [← List.take_append_drop m b, leNat_append, hl]
    have := leNat_lt (b.take m)
    rw [hl] at this
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]
  · rw [List.take_of_length_le (by omega), Nat.mod_eq_of_lt
      (lt_of_lt_of_le (leNat_lt b) (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- The number of the bytes from `k`: the number divided by `256^k`. -/
theorem leNat_drop (b : List UInt8) {k : Nat} (hk : k ≤ b.length) :
    leNat (b.drop k) = leNat b / 256 ^ k := by
  have hl : (b.take k).length = k := by simp [hk]
  conv_rhs => rw [← List.take_append_drop k b, leNat_append, hl]
  have := leNat_lt (b.take k)
  rw [hl] at this
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt this, Nat.zero_add]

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

/-- The `n` little-endian bytes of the number of `n` bytes are the bytes. -/
theorem littleEndianBytes_ofLeNat (n : Nat) (b : List UInt8) (hb : b.length = n) :
    HashSig.littleEndianBytes n (BitVec.ofNat (8 * n) (leNat b)) = b := by
  rw [littleEndianBytes_eq_leBytes]
  apply List.ext_getElem (by simp [leBytes, hb])
  intro k h1 h2
  have hk : k < b.length := h2
  have hlt : leNat b < 2 ^ (8 * n) := by
    have := leNat_lt b
    rw [hb, show 256 ^ n = 2 ^ (8 * n) by rw [pow_mul]; rfl] at this
    exact this
  apply UInt8.toNat_inj.mp
  simp only [leBytes, List.getElem_map, List.getElem_range, UInt8.toNat_ofNat',
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact leNat_div_mod b hk

theorem le18_ofLeNat (b : List UInt8) (hb : b.length = 18) :
    le18 (BitVec.ofNat 144 (leNat b)) = b :=
  littleEndianBytes_ofLeNat 18 b hb

/-- **`Truncate_18` of a hash output is its first 18 bytes.** -/
theorem le18_truncateHash (b : List UInt8) (hb : 18 ≤ b.length) :
    le18 (truncateHash (BitVec.ofNat 256 (leNat b))) = b.take 18 := by
  have h : truncateHash (BitVec.ofNat 256 (leNat b)) =
      BitVec.ofNat digestBits (leNat (b.take 18)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [truncateHash, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero,
      leNat_take, digestBits]
    rw [Nat.mod_mod_of_dvd _ (by decide), Nat.mod_mod_of_dvd _ (by decide)]
  rw [h]
  exact le18_ofLeNat _ (by simp [hb])

/-- Digests' bytes, concatenated, are `digestsPayload`. -/
theorem flatten_ofFn {n : Nat} (f : Fin n → Digest) :
    (List.ofFn fun i ↦ le18 (f i)).flatten = digestsPayload f := by
  show _ = List.flatten (List.map le18 (List.ofFn f))
  rw [List.map_ofFn]
  rfl

end NativeRustc
