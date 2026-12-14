module

public import LeanSphincs.Model.RandomPermutationModel

/-!
# A scheme with a winning condition, a proof device

The game without counts that the proofs start from (`Proof/Transfer/OnPaths.lean`) says itself when a
forgery wins. The proofs move games from
the random-oracle model to the random permutation with one theorem for every event (a forgery, a slow
signature), so their game takes the event as a parameter: a scheme with any types of requests, answers
and forgeries and a winning condition on the signing transcript and the forgery (`SchemeWithWin`,
`forgeryGameWithWin`). `Proof/Transfer/StatementGame.lean` reads the game without counts as one of these.
-/

@[expose] public section

open OracleComp OracleSpec

namespace leanSphincs.Transfer

open Model

/-- A scheme with a winning condition over the model's oracles: a seed sampler, key generation from a
seed, the signer answering a request, the verifier of a forgery, and the winning condition on the
signing transcript and the forgery. -/
structure SchemeWithWin (Seed PK SK Req Resp F : Type) where
  sampleSeed : ProbComp Seed
  generateKeys : Seed → OracleComp RandomPermutationOracles (PK × SK)
  sign : SK → Req → OracleComp RandomPermutationOracles Resp
  verify : PK → F → OracleComp RandomPermutationOracles Bool
  /-- The transcript and the forgery make a win (when the forgery verifies). -/
  winningCondition : QueryLog (Req →ₒ Resp) → F → Bool

variable {Seed PK SK Req Resp F : Type}

/-- The game: key generation, then the adversary, which queries coins, `π`, `π⁻¹` and the signing
oracle (each request and answer logged), then the verification of its forgery. -/
noncomputable def forgeryGameWithWin (scheme : SchemeWithWin Seed PK SK Req Resp F)
    (adversary : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) :
      OracleComp RandomPermutationOracles Bool := do
  let seed ← liftM scheme.sampleSeed
  let (pk, secretKey) ← scheme.generateKeys seed
  let ((forgery, log) : F × QueryLog (Req →ₒ Resp)) ←
    (simulateQ
      (QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
      QueryImpl.withLogging (spec := Req →ₒ Resp) (scheme.sign secretKey)) (adversary pk)).run
  let verified ← scheme.verify pk forgery
  return scheme.winningCondition log forgery && verified

end leanSphincs.Transfer

end
