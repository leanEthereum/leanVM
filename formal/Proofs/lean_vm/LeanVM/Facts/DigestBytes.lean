/-
  LeanVM.Facts.DigestBytes

  A digest's bytes (`bytesOfDigest`) read back as the digest (`digestOfBytes`).
-/

module

public import Spec.Aggregate.Verifier
import LeanVM.Protocol.KeccakHash

public section

namespace LeanVM.Aggregate

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- A word's eight little-endian bytes read back as the word. -/
private theorem ofLittleEndian_wordBytes (w : UInt64) : (ofLittleEndian (wordBytes w)).toUInt64 = w := by
  have hw : w.toNat < 2 ^ 64 := w.toNat_lt
  simp only [ofLittleEndian, wordBytes, HashSig.ofBigEndian, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_append, List.map_nil, List.reverse_append, List.reverse_cons, List.reverse_nil]
  apply UInt64.toNat_inj.mp
  simp only [Nat.toUInt64, Nat.reduceMul, UInt64.reduceOfNat, Nat.mul_one, Nat.mul_zero, UInt64.shiftRight_zero,
    List.cons_append, List.nil_append, List.foldl_cons, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow, Nat.zero_add, List.foldl_nil, UInt64.ofNat_add, UInt64.ofNat_mul,
    UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', Nat.mul_mod_mod, Nat.add_mod_mod, Nat.mod_add_mod]
  simp only [Nat.shiftRight_eq_div_pow]
  omega

/-- Words' bytes, `8 i` bytes in, are word `i`'s. -/
private theorem take_drop_flatMap_wordBytes (words : List UInt64) (i : Nat) (hi : i < words.length) :
    List.take 8 (List.drop (8 * i) (words.flatMap wordBytes)) = wordBytes words[i] := by
  induction words generalizing i with
  | nil => simp at hi
  | cons w rest ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
      exact List.take_left' (wordBytes_length w)
    | succ i =>
      have h_drop : 8 * (i + 1) = (wordBytes w).length + 8 * i := by rw [wordBytes_length]; omega
      rw [List.flatMap_cons, h_drop, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left]
      exact ih i (by simpa using hi)

/-- A digest's bytes read back as the digest. -/
theorem digestOfBytes_bytesOfDigest (digest : Digest256) :
    digestOfBytes (bytesOfDigest digest) = digest := by
  have h_len : (digestBytes digest).length = 32 := by
    simp only [digestBytes, List.length_flatMap, wordBytes_length, List.map_const',
      Vector.length_toList]
    rfl
  have h_bytes : (bytesOfDigest digest).toList = digestBytes digest := by
    apply List.ext_getElem (by simp [h_len])
    intro i h1 h2
    simp [bytesOfDigest, List.getD_eq_getElem?_getD, h2]
  apply Vector.ext
  intro i hi
  simp only [digestOfBytes, Vector.getElem_ofFn, h_bytes]
  have := take_drop_flatMap_wordBytes digest.toList i (by simp [hi])
  simp only [digestBytes]
  rw [this, ofLittleEndian_wordBytes]
  simp

end LeanVM.Aggregate
