/-
  LeanVM.Protocol.KeccakHash

  The Merkle node hash and the round trips of the digest encoding of `Statement.Field`.
-/

module

public import LeanVM.Semantics.Lemmas
public import Statement.Field
import FastFields.QuadExt
import FastFields.FieldWords

open EthLib.Cryptography.Hash.Keccak (Lanes4 keccak256ToLanes)

/-!
# Lemmas about the digest encoding

The hash and the digest encoding are defined in `Statement.RandomPermutation` and
`Statement.Field`, the Merkle node hash `hashPair` here. This module proves the round trips the
proofs use: a digest and its two field elements
(`digestOfScalars_digestScalars`, `digestScalars_digestOfScalars`).
-/

namespace LeanVM.Protocol

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

namespace KeccakHash

/-- The digest of a Merkle node (`hash_pair`, `crates/verifier/src/merkle.rs`): Keccak-256 of
the 64 bytes of its two children, left first. -/
def hashPair (left right : Lanes4) : Lanes4 :=
  keccak256ToLanes ⟨(left.bytes ++ right.bytes).toArray⟩

theorem kBytes_length (a : K) : (K.toBytes a).length = 8 := rfl

/-! ## The digest encoding -/

/-- Decoding the encoding of a digest gives the digest back. -/
theorem digestOfScalars_digestScalars (d : Lanes4) : digestFromHalves (digestHalves d) = d := by
  simp [digestFromHalves, digestHalves, limb_ofLimbs]

/-- Encoding a decoded pair gives the pair back: the encoding is a bijection between digests and
pairs of field elements. -/
theorem digestScalars_digestOfScalars (s : E × E) : digestHalves (digestFromHalves s) = s := by
  obtain ⟨a, b⟩ := s
  simp only [digestHalves, digestFromHalves, K.ofLane_lane, ofLimbs_limb]

end KeccakHash

end
end LeanVM.Protocol
