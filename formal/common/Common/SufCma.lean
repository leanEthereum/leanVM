module

public import Common.RandomPermutation
public import Statement.LeanXmss
public import Statement.LeanSphincs

/-!
# The SUF-CMA game in VCVio

The SUF-CMA game of `Statement/SufCma.lean` written in VCVio, over the oracles of
`Common/RandomPermutation.lean`, as the proofs of leanXMSS and leanSPHINCS use it: a scheme over
`π` (`Common.SufCma.Scheme`), the game with VCVio's logging oracle (`forgeryGame`), its uniform seed
(`HashSig.uniformMasterSeed`), bounds in `ℝ≥0∞` (`StronglyUnforgeable`), and both schemes in it
(`LeanXmss.RandomPermutationModel.sufCmaSchemeVcv`, `LeanXmssStronglyUnforgeableVcv`,
`Sphincs.RandomPermutationModel.sufCmaSchemeVcv`, `Sphincs.LeanSphincsStronglyUnforgeableVcv`).
`Common.SufCmaRpm` proves the statement's game from this one.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Common

/-! ## The SUF-CMA game of a hash-based signature scheme, in the random-permutation model -/

namespace SufCma

/-- **A signature scheme** over the model's oracles: a seed sampler, key generation from a seed, the
signer answering a request `SigningRequest` with `SigningResponse`, the verifier of a claimed
forgery `Forgery`, and the winning condition on the signing transcript and the forgery. Key
generation, the signer and the verifier hash with Keccak-256 over `π`
(`keccak256With queryPermutation`). -/
structure Scheme (Seed PublicKey SecretKey SigningRequest SigningResponse Forgery : Type) where
  /-- Sample the secret seed. -/
  sampleSeed : ProbComp Seed
  /-- Generate the keys from the seed. -/
  generateKeys : Seed → OracleComp RandomPermutationOracles (PublicKey × SecretKey)
  /-- Answer a signing request. -/
  sign : SecretKey → SigningRequest → OracleComp RandomPermutationOracles SigningResponse
  /-- Verify a claimed forgery. -/
  verify : PublicKey → Forgery → OracleComp RandomPermutationOracles Bool
  /-- The transcript and the forgery make a win (when the forgery verifies). -/
  winningCondition : QueryLog (SigningRequest →ₒ SigningResponse) → Forgery → Bool

variable {Seed PublicKey SecretKey SigningRequest SigningResponse Forgery : Type}

/-- The signer returned the forgery: some request with the forgery's message (`messageOfRequest`)
was answered with its signature. Any other signature of a signed message is a strong forgery. -/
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

/-- **The adversary's own permutation calls**: a call of `π` or `π⁻¹` costs one; a coin and a
signing request cost nothing. -/
def adversaryPermutationCost : RandomPermutationOracles.Domain ⊕ SigningRequest → ℕ
  | .inl t => permutationCallCost t
  | .inr _ => 0

/-- **The adversary's signing requests**: one each; a coin and a permutation call nothing. -/
def signingRequestCost : RandomPermutationOracles.Domain ⊕ SigningRequest → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- **`securityBits` bits of SUF-CMA security in the random-permutation model**, up to
`maxSignings` signatures: every adversary that itself makes at most `q` calls of `π` and `π⁻¹`
and at most `maxSignings` signing requests, on every path whatever the answers
(`QueryCostAtMost`), wins against the lazily sampled random permutation with probability at most
`(q + slack) · 2^-securityBits`. Key generation, the signer's answers (their grinding included)
and the forgery's verification are the game's, not charged to `q`. -/
def StronglyUnforgeable
    (scheme : Scheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (maxSignings slack securityBits : ℕ) : Prop :=
  ∀ q, ∀ adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (SigningRequest →ₒ SigningResponse)) Forgery,
    (∀ pk, QueryCostAtMost (adversary pk) adversaryPermutationCost q) →
    (∀ pk, QueryCostAtMost (adversary pk) signingRequestCost maxSignings) →
      Pr{let b ← runWithRandomPermutation (forgeryGame scheme adversary)}[b = true] ≤
        ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ securityBits

end SufCma

end Common

namespace HashSig

/-- **The key's seed `S_0`**, sampled uniformly in VCVio. -/
noncomputable def uniformMasterSeed : ProbComp MasterSeed :=
  letI := SampleableType.ofFintype MasterSeed
  $ᵗ MasterSeed

end HashSig

namespace LeanXmss

open HashSig

/-- The signing oracle answers a request with a signature, or `none` if the signer fails. -/
abbrev SigningOracleSpec := SigningRequest →ₒ Option Signature

namespace SigningTranscript

/-- A transcript is valid when no leaf index occurs twice. -/
abbrev NoLeafIndexReusedVcv (log : QueryLog SigningOracleSpec) : Prop :=
  (log.map fun entry => entry.1.leafIndex).Nodup

end SigningTranscript

namespace RandomPermutationModel

open Common Common.SufCma

/-- leanXMSS in the generic SUF-CMA game of VCVio, over `π` (`queryPermutation`): the seed, key
generation, the signer of a request, the verifier, and the winning condition: a valid transcript
without the forgery (`SignerReturnedForgery`). -/
noncomputable def sufCmaSchemeVcv :
    Scheme MasterSeed PublicKey SecretKey SigningRequest (Option Signature) Forgery where
  sampleSeed := uniformMasterSeed
  generateKeys := KeyGenerationAndSigning.keygenFromSeed queryPermutation
  sign sk request := KeyGenerationAndSigning.sign queryPermutation sk request.leafIndex
      request.message
  verify pk forgery := Verification.verify queryPermutation pk forgery.message forgery.signature
  winningCondition log forgery :=
    decide (SigningTranscript.NoLeafIndexReusedVcv log ∧
      ¬SignerReturnedForgery SigningRequest.message log forgery.message forgery.signature)

/-- **leanXMSS in the random-permutation model, in VCVio**: `LeanXmssStronglyUnforgeable` with the
game of VCVio and the bound `(q + 2^10) · 2^-127` in `ℝ≥0∞`. -/
abbrev LeanXmssStronglyUnforgeableVcv : Prop :=
  StronglyUnforgeable sufCmaSchemeVcv lifetime securitySlack 127

end RandomPermutationModel

end LeanXmss

namespace Sphincs

open HashSig

namespace RandomPermutationModel

open Common Common.SufCma

/-- leanSPHINCS in the generic SUF-CMA game of VCVio, over `π` (`queryPermutation`): the seed
`SK.seed`, key generation, the deterministic signer, the verifier, and the winning condition: a
forgery the signer did not return (`SignerReturnedForgery`). -/
noncomputable def sufCmaSchemeVcv :
    Scheme MasterSeed PublicKey SecretKey Message (Option Signature) Forgery where
  sampleSeed := uniformMasterSeed
  generateKeys := KeyGenerationAndSigning.keygenFromSeed queryPermutation
  sign sk message := KeyGenerationAndSigning.sign queryPermutation sk message
  verify pk forgery := Verification.verify queryPermutation pk forgery.message forgery.signature
  winningCondition log forgery :=
    decide (¬SignerReturnedForgery id log forgery.message forgery.signature)

end RandomPermutationModel

/-- **leanSPHINCS in the random-permutation model, in VCVio**: `LeanSphincsStronglyUnforgeable`
with the game of VCVio and the bound `(q + 2^19) · 2^-127` in `ℝ≥0∞`. -/
abbrev LeanSphincsStronglyUnforgeableVcv : Prop :=
  Common.SufCma.StronglyUnforgeable RandomPermutationModel.sufCmaSchemeVcv signatureLimit
    securitySlack 127

end Sphincs

end
