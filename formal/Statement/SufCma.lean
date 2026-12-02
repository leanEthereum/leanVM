module

public import Statement.Probability

/-!
# The SUF-CMA game

The SUF-CMA game of a hash-based signature scheme in the random-permutation model, over the model's
computations (`Probability.lean`, namespace `Rpm`): a scheme over `π` (`SufCma.Scheme`), the
forgery game, and `bits` bits of security (`StronglyUnforgeable`): the adversary's own calls of `π`
and `π⁻¹` bound its winning probability; the honest parties' hashing is not charged to it. The game
has one key and 32-byte messages. leanXMSS and leanSPHINCS are stated with it.
-/

@[expose] public section

namespace Rpm

namespace SufCma

/-! ## The SUF-CMA game of a hash-based signature scheme, in the random-permutation model -/

/-- **An adversary's query**: a query of the model (a coin, `π` or `π⁻¹`), or a signing request. -/
abbrev AdversaryQuery (SigningRequest : Type) := Query ⊕ SigningRequest

/-- The answers to an adversary's query: the model's to its queries, a `SigningResponse` to a
signing request. -/
@[reducible] def AdversaryQuery.Answer {SigningRequest : Type} (SigningResponse : Type) :
    AdversaryQuery SigningRequest → Type
  | .inl q => q.Answer
  | .inr _ => SigningResponse

/-- **An adversary**: from the public key, a computation that asks the model's queries and signing
requests, and returns a claimed forgery. -/
abbrev Adversary (PublicKey SigningRequest SigningResponse Forgery : Type) :=
  PublicKey → Comp (AdversaryQuery SigningRequest) (AdversaryQuery.Answer SigningResponse) Forgery

/-- **A signing transcript**: each signing request with its answer, in the order asked. -/
abbrev SigningLog (SigningRequest SigningResponse : Type) := List (SigningRequest × SigningResponse)

/-- **A signature scheme** over the model: a seed sampler, key generation from a seed, the signer
answering a request `SigningRequest` with `SigningResponse`, the verifier of a claimed forgery
`Forgery`, and the winning condition on the signing transcript and the forgery. Key generation, the
signer and the verifier hash with Keccak-256 over `π` (`keccak256With queryPermutation`). -/
structure Scheme (Seed PublicKey SecretKey SigningRequest SigningResponse Forgery : Type) where
  /-- Sample the secret seed, from coins alone: the schemes' samplers call neither `π` nor `π⁻¹`
  (`sampleMasterSeed`), which the game would not charge. -/
  sampleSeed : RpmComp Seed
  /-- Generate the keys from the seed. -/
  generateKeys : Seed → RpmComp (PublicKey × SecretKey)
  /-- Answer a signing request. -/
  sign : SecretKey → SigningRequest → RpmComp SigningResponse
  /-- Verify a claimed forgery. -/
  verify : PublicKey → Forgery → RpmComp Bool
  /-- The transcript and the forgery make a win (when the forgery verifies). -/
  winningCondition : SigningLog SigningRequest SigningResponse → Forgery → Bool

variable {Seed PublicKey SecretKey SigningRequest SigningResponse Forgery : Type}

/-- The signer returned the forgery: some request with the forgery's message (`messageOfRequest`)
was answered with its signature. Any other signature of a signed message is a strong forgery. -/
abbrev SignerReturnedForgery {Message Signature : Type}
    (messageOfRequest : SigningRequest → Message)
    (log : SigningLog SigningRequest (Option Signature)) (forgedMessage : Message)
    (forgedSignature : Signature) : Prop :=
  ∃ entry ∈ log, messageOfRequest entry.1 = forgedMessage ∧ entry.2 = some forgedSignature

/-- **The adversary's queries answered** under the secret key `secretKey`, the signing transcript
the state: a query of the model is asked of the model; a signing request is answered by the signer,
and the request and its answer appended to the transcript. -/
def answerAdversary
    (scheme : Scheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (secretKey : SecretKey) : (q : AdversaryQuery SigningRequest) →
      StateT (SigningLog SigningRequest SigningResponse) RpmComp (q.Answer SigningResponse)
  | .inl q => StateT.lift (Comp.ask q)
  | .inr request => fun log ↦
    (fun response ↦ (response, log ++ [(request, response)])) <$> scheme.sign secretKey request

/-- **The game**: key generation from a sampled seed, then the adversary on the public key, its
queries answered by `answerAdversary` from an empty transcript, then the verification of its
forgery. -/
def forgeryGame
    (scheme : Scheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (adversary : Adversary PublicKey SigningRequest SigningResponse Forgery) : RpmComp Bool := do
  let seed ← scheme.sampleSeed
  let keys ← scheme.generateKeys seed
  let outcome ← ((adversary keys.1).interp (answerAdversary scheme keys.2)).run []
  let verified ← scheme.verify keys.1 outcome.1
  pure (scheme.winningCondition outcome.2 outcome.1 && verified)

/-- **The adversary's own permutation calls**: a call of `π` or `π⁻¹` costs one; a coin and a
signing request cost nothing. -/
def adversaryPermutationCost : AdversaryQuery SigningRequest → Nat
  | .inl q => permutationCallCost q
  | .inr _ => 0

/-- **The adversary's signing requests**: one each; a coin and a permutation call nothing. -/
def signingRequestCost : AdversaryQuery SigningRequest → Nat
  | .inl _ => 0
  | .inr _ => 1

/-- **`securityBits` bits of SUF-CMA security in the random-permutation model**, up to
`maxSignings` signatures: every adversary that itself makes at most `q` calls of `π` and `π⁻¹`
and at most `maxSignings` signing requests, on every path whatever the answers
(`Comp.QueryCostAtMost`), wins against the lazily sampled random permutation (`run`) with
probability at most `(q + slack) / 2^securityBits`. Key generation, the signer's answers (their
grinding included) and the forgery's verification are the game's, not charged to `q`. -/
def StronglyUnforgeable
    (scheme : Scheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (maxSignings slack securityBits : Nat) : Prop :=
  ∀ (q : Nat) (adversary : Adversary PublicKey SigningRequest SigningResponse Forgery),
    (∀ pk, (adversary pk).QueryCostAtMost adversaryPermutationCost q) →
    (∀ pk, (adversary pk).QueryCostAtMost signingRequestCost maxSignings) →
      Pr (run (forgeryGame scheme adversary)) (· = true) ≤ ((q : Rat) + slack) / 2 ^ securityBits

end SufCma

end Rpm

end
