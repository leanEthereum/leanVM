module

public import Common.RandomPermutation

/-!
# The SUF-CMA game in VCVio

The SUF-CMA game of `HashSignatures/Statement/SufCma.lean` in VCVio, over the oracles of
`Common/RandomPermutation.lean`, as the proofs of leanXMSS and leanSPHINCS use it: a scheme over
`π` (`Common.SufCma.Scheme`), the game with VCVio's logging oracle (`forgeryGame`) and bounds in
`ℝ≥0∞` (`StronglyUnforgeable`). Each scheme in it is in its own project (`LeanXmss/Vcv.lean`,
`Sphincs/Vcv.lean`). `Common.SufCmaRpm` proves the statement's game from this one.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Common

namespace SufCma

/-- **A signature scheme** over the model's oracles: a seed sampler, key generation from a seed, the
signer answering a request `SigningRequest` with `SigningResponse`, the verifier of a claimed
forgery `Forgery`, and the winning condition on the signing transcript and the forgery. -/
structure Scheme (Seed PublicKey SecretKey SigningRequest SigningResponse Forgery : Type) where
  sampleSeed : ProbComp Seed
  generateKeys : Seed → OracleComp RandomPermutationOracles (PublicKey × SecretKey)
  sign : SecretKey → SigningRequest → OracleComp RandomPermutationOracles SigningResponse
  verify : PublicKey → Forgery → OracleComp RandomPermutationOracles Bool
  /-- The transcript and the forgery make a win (when the forgery verifies). -/
  winningCondition : QueryLog (SigningRequest →ₒ SigningResponse) → Forgery → Bool

variable {Seed PublicKey SecretKey SigningRequest SigningResponse Forgery : Type}

/-- The signer returned the forgery: some request with the forgery's message (`messageOfRequest`)
was answered with its signature. -/
abbrev SignerReturnedForgery {Message Signature : Type}
    (messageOfRequest : SigningRequest → Message)
    (log : QueryLog (SigningRequest →ₒ Option Signature)) (forgedMessage : Message)
    (forgedSignature : Signature) : Prop :=
  ∃ entry ∈ log, messageOfRequest entry.1 = forgedMessage ∧ entry.2 = some forgedSignature

/-- **The game**: key generation, then the adversary, which queries coins, `π`, `π⁻¹` and the
signing oracle (each request and answer logged), then the verification of its forgery. -/
noncomputable def forgeryGame
    (scheme : Scheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (SigningRequest →ₒ SigningResponse)) Forgery) :
      OracleComp RandomPermutationOracles Bool := do
  let seed ← liftM scheme.sampleSeed
  let (pk, secretKey) ← scheme.generateKeys seed
  let ((forgery, log) : Forgery × QueryLog (SigningRequest →ₒ SigningResponse)) ←
    (simulateQ
      (QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (SigningRequest →ₒ SigningResponse))
          (OracleComp RandomPermutationOracles)) +
      QueryImpl.withLogging (spec := SigningRequest →ₒ SigningResponse) (scheme.sign secretKey))
        (adversary pk)).run
  let verified ← scheme.verify pk forgery
  return scheme.winningCondition log forgery && verified

def adversaryPermutationCost : RandomPermutationOracles.Domain ⊕ SigningRequest → ℕ
  | .inl t => permutationCallCost t
  | .inr _ => 0

def signingRequestCost : RandomPermutationOracles.Domain ⊕ SigningRequest → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- **`securityBits` bits of SUF-CMA security in the random-permutation model, in VCVio**: the
statement's `Rpm.SufCma.StronglyUnforgeable` with VCVio's game and the bound
`(q + slack) · 2^-securityBits` in `ℝ≥0∞`. -/
def StronglyUnforgeable
    (scheme : Scheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (maxSignings slack securityBits : ℕ) : Prop :=
  ∀ q : ℕ, ∀ adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (SigningRequest →ₒ SigningResponse)) Forgery,
    (∀ pk : PublicKey, QueryCostAtMost (adversary pk) adversaryPermutationCost q) →
    (∀ pk : PublicKey, QueryCostAtMost (adversary pk) signingRequestCost maxSignings) →
      Pr{let b ← runWithRandomPermutation (forgeryGame scheme adversary)}[b = true] ≤
        ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ securityBits

end SufCma

end Common

end
