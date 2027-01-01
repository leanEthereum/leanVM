/-
  LeanVM.Protocol.KeccakHash

  Lemmas about the byte encodings and the digest encoding of `Spec.Keccak`.
-/

module

import LeanVM.Semantics.Lemmas
public import Spec.Field
import Common.KBits
import LeanVM.Parameters.Field
import Mathlib.Tactic.NormNum

/-!
# Lemmas about the digest encoding

The hash and the digest encoding are defined in `Spec.Keccak` and
`Spec.Field`, the Merkle node hash `hashPair` here. This module proves the round trips the
proofs use: a digest and its two field elements
(`digestOfScalars_digestScalars`, `digestScalars_digestOfScalars`), and the lengths and
injectivity of the byte encodings.
-/

namespace LeanVM.Protocol

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

namespace KeccakHash

/-- The digest of a Merkle node (`hash_pair`, `crates/verifier/src/merkle.rs`): Keccak-256 of
the 64 bytes of its two children, left first. -/
def hashPair (left right : Digest256) : Digest256 := keccak256 (digestBytes left ++ digestBytes right)

/-- The digest two field elements encode in their low limbs, the inverse of `digestHalves`. -/
def digestFromHalves (halves : E × E) : Digest256 :=
  #v[(halves.1.limb 0).lane, (halves.1.limb 1).lane, (halves.2.limb 0).lane,
    (halves.2.limb 1).lane]

/-! ## Bytes -/

theorem wordBytes_length (w : UInt64) : (wordBytes w).length = 8 := rfl

/-- The bytes of words: eight a word. -/
theorem length_flatMap_wordBytes (words : List UInt64) :
    (words.flatMap wordBytes).length = 8 * words.length := by
  induction words with
  | nil => rfl
  | cons w words ih =>
    rw [List.flatMap_cons, List.length_append, ih, wordBytes_length, List.length_cons]
    omega

/-- A word is read back from its eight bytes. -/
theorem wordBytes_injective : Function.Injective wordBytes := by
  intro a b h
  simp only [wordBytes, List.range, List.range.loop, List.map_cons, List.map_nil,
    List.cons.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  apply UInt64.toNat_inj.mp
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  replace h0 := congrArg UInt8.toNat h0
  replace h1 := congrArg UInt8.toNat h1
  replace h2 := congrArg UInt8.toNat h2
  replace h3 := congrArg UInt8.toNat h3
  replace h4 := congrArg UInt8.toNat h4
  replace h5 := congrArg UInt8.toNat h5
  replace h6 := congrArg UInt8.toNat h6
  replace h7 := congrArg UInt8.toNat h7
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mul_zero, Nat.mul_one] at h0 h1 h2 h3 h4 h5 h6 h7
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 ha hb
  omega

theorem kBytes_injective : Function.Injective K.toBytes := fun _ _ h ↦
  K.lane_injective (wordBytes_injective h)

theorem digestBytes_length (d : Digest256) : (digestBytes d).length = 32 := by
  obtain ⟨⟨l⟩, hl⟩ := d
  match l, hl with
  | [_, _, _, _], _ => rfl

theorem kBytes_length (a : K) : (K.toBytes a).length = 8 := rfl

/-- Digests are read back from their bytes. -/
theorem digestBytes_injective : Function.Injective digestBytes := by
  rintro ⟨⟨l⟩, hl⟩ ⟨⟨l'⟩, hl'⟩ h
  match l, hl, l', hl' with
  | [a0, a1, a2, a3], _, [b0, b1, b2, b3], _ =>
    simp only [digestBytes, Vector.toList_mk, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at h
    obtain ⟨e0, h⟩ := List.append_inj h (by rfl)
    obtain ⟨e1, h⟩ := List.append_inj h (by rfl)
    obtain ⟨e2, e3⟩ := List.append_inj h (by rfl)
    rw [wordBytes_injective e0, wordBytes_injective e1, wordBytes_injective e2,
      wordBytes_injective e3]

/-! ## The digest encoding -/

/-- Decoding the encoding of a digest gives the digest back. -/
theorem digestOfScalars_digestScalars (d : Digest256) : digestFromHalves (digestHalves d) = d := by
  obtain ⟨⟨l⟩, hl⟩ := d
  match l, hl with
  | [_, _, _, _], _ => simp [digestFromHalves, digestHalves, limb_ofLimbs]

/-- Encoding a decoded pair with zero top limbs gives the pair back: the encoding is a bijection
between digests and pairs of field elements with zero top limbs. -/
theorem digestScalars_digestOfScalars (s : E × E) (h1 : s.1.limb 2 = 0) (h2 : s.2.limb 2 = 0) :
    digestHalves (digestFromHalves s) = s := by
  obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩ := s
  obtain rfl : a2 = 0 := h1
  obtain rfl : b2 = 0 := h2
  rfl

end KeccakHash

end
end LeanVM.Protocol
