module

public import LeanSphincs.Model.SignatureScheme

/-!
# Correctness of a signature scheme

A scheme is correct in the random permutation model when no adversary finds a seed and a message
for which signing fails under the keys of that seed: the signer returns no signature, or the verifier
rejects the signature it returns. The adversary chooses the seed and the message after its calls of
`π` and `π⁻¹`.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Model

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- The correctness game: the adversary queries coins, `π` and `π⁻¹` and chooses a seed and a
message; then key generation from that seed, the signer on that message, and the verifier on the
message and the signature. The game rejects when the signer returns no signature. -/
def correctnessGame (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adversary : OracleComp RandomPermutationOracles (Seed × Message)) :
    OracleComp RandomPermutationOracles Bool := do
  let (seed, message) ← adversary
  let (publicKey, secretKey) ← scheme.generateKeys seed
  let response ← scheme.sign secretKey message
  match response with
  | some signature => scheme.verify publicKey message signature
  | none => pure false

/-- Correctness up to `failure`: against every adversary that itself makes at most `q ≥ 1` calls of
`π` and `π⁻¹` on every path, the correctness game run against the lazily sampled random permutation
rejects with probability at most `failure q`. The calls of key generation, of the signer and of the
verifier are not charged to `q`. -/
def Correct (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (failure : ℕ → ℝ≥0∞) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ adversary : OracleComp RandomPermutationOracles (Seed × Message),
    QueryCostAtMost adversary permutationCallCost q →
      Pr{let accepted ← runWithRandomPermutation (correctnessGame scheme adversary)}[
        accepted = false] ≤ failure q

end leanSphincs.Model

end
