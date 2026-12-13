/-
  Snark.Sponge.KeccakHash

  Lemmas about the byte encodings and the digest encoding of `Spec.Common.Keccak`.
-/

module

public import Common.Field
public import Common.KeccakLanes
import Common.KeccakLanes
public import Spec.Common.Field
import Common.Field
import Mathlib.Tactic.NormNum

/-!
# Lemmas about the digest encoding

The hash and the digest encoding are defined in `Spec.Common.Keccak` and
`Spec.Common.Field`, the Merkle node hash `hashPair` here. This module proves the round trips the
proofs use: a digest and its two field elements
(`digestOfScalars_digestScalars`, `digestScalars_digestOfScalars`), and the lengths and
injectivity of the byte encodings.
-/

namespace Snark

open Common.Parameters Common Common.KeccakHash

@[expose] public section

namespace KeccakHash

/-- The digest of a Merkle node: Keccak-256 of the 64 bytes of its two children, left first. -/
def hashPair (left right : Digest256) : Digest256 := keccak256 (digestBytes left ++ digestBytes right)

/-! ## Bytes -/

-- `wordBytes_length` and `wordBytes_injective` are `Common.KeccakLanes`'s.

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

/-- Encoding a decoded pair gives the pair back: the encoding is a bijection between digests and
pairs of field elements. -/
theorem digestScalars_digestOfScalars (s : E × E) : digestHalves (digestFromHalves s) = s := by
  obtain ⟨a, b⟩ := s
  simp only [digestHalves, digestFromHalves, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ, K.ofLane_lane, ofLimbs_limb]

end KeccakHash

end
end Snark
