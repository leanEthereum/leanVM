module

public import Statement.Probability

/-!
# The SUF-CMA game

The SUF-CMA game of a hash-based signature scheme in the random-permutation model (`SufCma`), over
the model's computations (`Probability.lean`): a scheme over `π`, the forgery game, and
`securityBits` bits of security (`StronglyUnforgeable`): the adversary's own calls of `π` and `π⁻¹`
bound its winning probability; the honest parties' hashing is not charged to it. The game has one
key and 36-byte messages. leanXMSS and leanSPHINCS are stated with it.
-/

@[expose] public section

namespace Rpm

/-! ## The SUF-CMA game of a hash-based signature scheme, in the random-permutation model -/

namespace SufCma

/-- An adversary's query: one of the model's (a coin, `π` or `π⁻¹`), or a signing request. -/
abbrev AdversaryQuery (SigningRequest : Type) := Query ⊕ SigningRequest

/-- The answers: the model's to its queries, a `SigningResponse` to a signing request. -/
@[reducible] def AdversaryQuery.Answer {SigningRequest : Type} (SigningResponse : Type) :
    AdversaryQuery SigningRequest → Type
  | .inl q => q.Answer
  | .inr _ => SigningResponse

/-- **An adversary**: from the public key, a computation asking the model's queries and signing
requests, which returns a claimed forgery. -/
abbrev Adversary (PublicKey SigningRequest SigningResponse Forgery : Type) :=
  PublicKey → Free (AdversaryQuery SigningRequest) (AdversaryQuery.Answer SigningResponse) Forgery

/-- A signing transcript: each request with its answer, in the order asked. -/
abbrev SigningLog (SigningRequest SigningResponse : Type) := List (SigningRequest × SigningResponse)

/-- **A signature scheme** over the model: a seed sampler, which flips coins only, key generation
from a seed, the signer answering a request `SigningRequest` with `SigningResponse`, the verifier of
a claimed forgery `Forgery`, and the winning condition on the signing transcript and the forgery.
Key generation, the signer and the verifier hash with Keccak-256 over `π`
(`keccak256With queryPermutation`), and key generation and the signer derive secrets with SHAKE256
over the same `π`. -/
structure Scheme (Seed PublicKey SecretKey SigningRequest SigningResponse Forgery : Type) where
  sampleSeed : Coins Seed
  generateKeys : Seed → Comp (PublicKey × SecretKey)
  sign : SecretKey → SigningRequest → Comp SigningResponse
  verify : PublicKey → Forgery → Comp Bool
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

/-- **The adversary's queries answered** under `secretKey`, the transcript the state: a query of the
model is asked of the model; a signing request is answered by the signer and appended, with its
answer, to the transcript. -/
def answerAdversary
    (scheme : Scheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (secretKey : SecretKey) : (q : AdversaryQuery SigningRequest) →
      StateT (SigningLog SigningRequest SigningResponse) Comp (q.Answer SigningResponse)
  | .inl q => StateT.lift (Free.ask q)
  | .inr request => fun log ↦
    (fun response ↦ (response, log ++ [(request, response)])) <$> scheme.sign secretKey request

/-- **The game**: the seed (its coins asked of the model), key generation, then the adversary, its
queries answered by `answerAdversary` from an empty transcript, then the verification of its
forgery. -/
def forgeryGame
    (scheme : Scheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (adversary : Adversary PublicKey SigningRequest SigningResponse Forgery) : Comp Bool := do
  let seed ← scheme.sampleSeed.toComp
  let (publicKey, secretKey) ← scheme.generateKeys seed
  let (forgery, transcript) ←
    ((adversary publicKey).interp (answerAdversary scheme secretKey)).run []
  let verified ← scheme.verify publicKey forgery
  pure (scheme.winningCondition transcript forgery && verified)

def adversaryPermutationCost : AdversaryQuery SigningRequest → Nat
  | .inl q => permutationCallCost q
  | .inr _ => 0

def signingRequestCost : AdversaryQuery SigningRequest → Nat
  | .inl _ => 0
  | .inr _ => 1

/-- **`securityBits` bits of SUF-CMA security in the random-permutation model**, up to
`maxSignings` signatures: every adversary that itself makes at most `q` calls of `π` and `π⁻¹`
and at most `maxSignings` signing requests, on every path whatever the answers
(`Free.QueryCostAtMost`), wins against the lazily sampled random permutation (`run`) with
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
