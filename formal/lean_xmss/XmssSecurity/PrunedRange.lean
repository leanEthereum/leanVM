module

public import XmssSecurity.PrunedFullRange
public import XmssSecurity.PackedBounds

/-! # The single-key forgery game for a packed leanXMSS range

The full range specializes to the full-key game, including its direct-query bound.
-/

public section

namespace LeanXmss.Pruned

open HashSig HashSig.OverPermutation Verification KeyGenerationAndSigning
open RandomPermutationModel
open LeanVM.Semantics (KeccakState)

/-- An inclusive, nonempty leaf range fixed before the secret key is sampled. -/
structure LeafRange where
  first : LeafIndex
  last : LeafIndex
  ordered : first.val ≤ last.val

/-- A leaf lies between the inclusive endpoints of its range. -/
abbrev LeafRange.Contains (r : LeafRange) (k : LeafIndex) : Prop :=
  r.first.val ≤ k.val ∧ k.val ≤ r.last.val

/-- The signature game uses a range signer and the ordinary packed verifier.
Every request is logged. The submitted forgery may name any leaf, including one outside the range.
-/
@[expose] def scheme (r : LeafRange) : Rpm.SufCma.Scheme SecretKey PublicKey SecretKey
    SigningRequest
    (Option Signature) Forgery :=
  { sufCmaScheme with
    generateKeys := fun sk ↦ (·, sk) <$> prunedKeygen Rpm.queryPermutation sk r.first r.last
    sign := fun sk req ↦ prunedSign Rpm.queryPermutation sk r.first r.last req.leafIndex req.message
        }

/-- Full-range specialization preserves the entire interactive game, including oracle requests. -/
theorem scheme_full : scheme ⟨fullFirst, fullLast, Nat.zero_le _⟩ = sufCmaScheme := by
  simp only [scheme, prunedKeygen_full, prunedSign_full]
  rfl

/-- With the full key and at most `q` direct permutation queries, forgery has probability
at most `q/2^138` for every positive `q` and unrestricted signing requests. -/
theorem fullRange_direct_bits (q : Nat) (hq : 1 ≤ q)
    (a : Rpm.SufCma.Adversary PublicKey SigningRequest (Option Signature) Forgery)
    (hd : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame (scheme ⟨fullFirst, fullLast, Nat.zero_le _⟩) a))
      (· = true) ≤ (q : Rat) / 2 ^ 138 := by
  rw [scheme_full]
  exact XmssSecurity.packed_direct_bits_138 q hq a hd

end LeanXmss.Pruned

end
