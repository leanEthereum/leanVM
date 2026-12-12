module

public import LeanSphincs.Model.SignatureScheme

/-!
# The costs of the honest parties

The work of the honest parties, in calls of `π`. The worst case of key generation and of one
verification, with probability one over the random permutation (`CostsAtMost`). A signature within a
number of calls, for a message chosen by an adversary that sees the public key and earlier
signatures, except with a small probability (`SignsWithin`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Model

/-- A computation with the total cost of the queries it makes, a query `t` costing `cost t`. -/
noncomputable def withQueryCost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (cost : ι → ℕ)
    (oa : OracleComp spec α) : OracleComp spec (α × ℕ) :=
  OracleComp.construct (fun a ↦ pure (a, 0))
    (fun t _ next ↦ do
      let u ← liftM (spec.query t)
      let r ← next u
      pure (r.1, cost t + r.2)) oa

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- The fixed costs of the honest parties: with probability one over the random permutation, key
generation from any seed makes at most `keygenCalls` calls of `π`, and a verification of any message
and signature at most `verifyCalls`. -/
structure CostsAtMost
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (keygenCalls verifyCalls : ℕ) : Prop where
  keygen : ∀ seed : Seed,
    Pr{let out ← runWithRandomPermutation
        (withQueryCost permutationCallCost (scheme.generateKeys seed))}[keygenCalls < out.2] = 0
  verify : ∀ (publicKey : PublicKey) (message : Message) (signature : Signature),
    Pr{let out ← runWithRandomPermutation
        (withQueryCost permutationCallCost (scheme.verify publicKey message signature))}[
      verifyCalls < out.2] = 0

/-- The adversary's own calls of `π` and `π⁻¹`, one each; coins and signing requests cost nothing here. -/
def ownCalls : RandomPermutationOracles.Domain ⊕ Message → ℕ
  | .inl t => permutationCallCost t
  | .inr _ => 0

/-- The adversary's signing requests, one each. -/
def signingRequests : RandomPermutationOracles.Domain ⊕ Message → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Key generation from a uniform seed; the adversary, on the public key, with `π`, `π⁻¹` and the
signing oracle, outputs a message; the signer signs it. Returns the answer and the signer's calls of
`π` for that message. -/
noncomputable def signingCostGame
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) Message) :
    OracleComp RandomPermutationOracles (Option Signature × ℕ) := do
  let seed ← liftM scheme.sampleSeed
  let (publicKey, secretKey) ← scheme.generateKeys seed
  let message ← simulateQ
    (QueryImpl.ofLift RandomPermutationOracles (OracleComp RandomPermutationOracles) +
      (scheme.sign secretKey : QueryImpl (Message →ₒ Option Signature) _)) (adversary publicKey)
  withQueryCost permutationCallCost (scheme.sign secretKey message)

/-- Signing within `calls` calls of `π`, for a message an adversary chooses: every adversary that, on
any public key, makes at most `q` calls of `π` and `π⁻¹` and at most `maxSignings` signing requests,
on every path, and then outputs a message, makes the signer of that message return no signature or
make more than `calls` calls of `π` with probability at most `failure q`, the key coming from a
uniform seed (`signingCostGame`). -/
def SignsWithin
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (maxSignings calls : ℕ) (failure : ℕ → ℝ≥0∞) : Prop :=
  ∀ q : ℕ, ∀ adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) Message,
    (∀ publicKey, QueryCostAtMost (adversary publicKey) ownCalls q) →
    (∀ publicKey, QueryCostAtMost (adversary publicKey) signingRequests maxSignings) →
      Pr{let out ← runWithRandomPermutation (signingCostGame scheme adversary)}[
        out.1 = none ∨ calls < out.2] ≤ failure q

end leanSphincs.Model

end
