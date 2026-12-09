module

public import NativeRustc.Digest
public import NativeRustc.Keccak.Hasher
public import Statement.LeanSphincs

/-!
# The 18-byte truncation of Keccak-256

`H` over Keccak-f[1600] is the little-endian number of `hashBytes` (`keccakHash_eq`); the statement's
`truncateHash` of it is the number of its first 18 bytes, so its bytes is `(hashBytes x).take 18`
(`le18_truncateHash`); a number's `n` little-endian bytes read back (`littleEndianBytes_ofLeNat`,
`le18_ofLeNat`).
-/

@[expose] public section

namespace NativeRustc

open LeanVM.Protocol.KeccakHash HashSig HashSig.OverPermutation NativeRustc.Keccak Native.Keccak

/-- The 18 bytes of a statement digest (`Sphincs.Digest`, whose width is `Sphincs.digestBits`):
`le18`, which the proofs state on the statement's own type. -/
def le18s (d : _root_.Sphincs.Digest) : List UInt8 := littleEndianBytes 18 d

theorem length_le18s (d : _root_.Sphincs.Digest) : (le18s d).length = 18 := length_le18 d

theorem leNat_le18s (d : _root_.Sphincs.Digest) : leNat (le18s d) = d.toNat := leNat_le18 d

theorem le18s_inj {d d' : _root_.Sphincs.Digest} : le18s d = le18s d' ↔ d = d' := le18_inj

/-- Digests' bytes, concatenated, are the statement's `digestsPayload`. -/
theorem flatten_ofFn_s {n : Nat} (f : Fin n → _root_.Sphincs.Digest) :
    (List.ofFn fun i ↦ le18s (f i)).flatten = _root_.Sphincs.digestsPayload f := by
  show _ = List.flatten (List.map le18s (List.ofFn f))
  rw [List.map_ofFn]
  rfl

/-- `H` over Keccak-f[1600] is the little-endian number of Keccak-256's bytes. -/
theorem keccakHash_eq (input : HashInput) :
    Id.run (keccakHash (m := Id) LeanVM.Semantics.keccakF1600 input) =
      BitVec.ofNat 256 (leNat (hashBytes input)) := by
  rw [keccakHash, Id.run_map]
  rfl

theorem length_hashBytes (input : HashInput) : (hashBytes input).length = 32 := by
  rw [hashBytes, show digestBytes (keccak256 input) = wordsBytes (keccak256 input).toList from rfl,
    Proof.length_wordsBytes]
  simp

/-- A number of `n` bytes read back. -/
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
    le18s (BitVec.ofNat 144 (leNat b)) = b :=
  littleEndianBytes_ofLeNat 18 b hb

/-- **`Trunc_18` of `H`** has the first 18 bytes of Keccak-256 as its bytes. -/
theorem le18_truncateHash (input : HashInput) :
    le18s (_root_.Sphincs.truncateHash
        (Id.run (keccakHash (m := Id) LeanVM.Semantics.keccakF1600 input))) =
      (hashBytes input).take 18 := by
  have hl := length_hashBytes input
  have ht : ((hashBytes input).take 18).length = 18 := by simp [hl]
  suffices key : _root_.Sphincs.truncateHash
      (Id.run (keccakHash (m := Id) LeanVM.Semantics.keccakF1600 input)) =
      BitVec.ofNat 144 (leNat ((hashBytes input).take 18)) by
    rw [key, le18_ofLeNat _ ht]
  apply BitVec.eq_of_toNat_eq
  have hsplit := leNat_append ((hashBytes input).take 18) ((hashBytes input).drop 18)
  rw [List.take_append_drop, ht] at hsplit
  have hlt := leNat_lt ((hashBytes input).take 18)
  rw [ht] at hlt
  rw [keccakHash_eq, _root_.Sphincs.truncateHash, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.shiftRight_zero]
  show leNat (hashBytes input) % 2 ^ 256 % 2 ^ 144 = leNat ((hashBytes input).take 18) % 2 ^ 144
  have h256 : (256 : Nat) ^ 18 = 2 ^ 144 := by norm_num
  have h2 : (2 : Nat) ^ 256 = 2 ^ 144 * 2 ^ 112 := by norm_num
  rw [h256] at hlt hsplit
  rw [hsplit, h2, Nat.mod_mul_right_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

end NativeRustc
