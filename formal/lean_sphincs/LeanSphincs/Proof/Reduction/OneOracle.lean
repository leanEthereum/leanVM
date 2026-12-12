module

public import LeanSphincs.Proof.Rom.Game
public import LeanSphincs.Proof.Scheme.Table

@[expose] public section

/-!
# The game of the one-oracle world

The SUF-CMA game of `Proof/Rom/Game.lean` with the Keccak-256 oracle alone (`OracleWorld`): the signer
reads its SHAKE256 answers from a table (`ShakeTable`), and the adversary has no SHAKE256 oracle.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs

variable [Params]

namespace Security

/-- An adversary of the one-oracle world: from the public key, it outputs a forgery. -/
structure Adversary where
  main : PublicKey → OracleComp (OracleWorld + SigningSpec) SignedMessage

/-- The lazily sampled random oracle, at a cost of one per hash query; uniform randomness is free. -/
noncomputable def countedOracle :=
  (unifFwdImpl HashSpec + (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))).withAddCost
    (fun | .inl _ => (0 : Nat) | .inr _ => 1)

noncomputable def signingOracle [ShakeTable] (sk : Seeded.SecretKey) :
    QueryImpl SigningSpec (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) :=
  QueryImpl.withLogging fun request =>
    liftM (Seeded.sign sk request : OracleComp HashSpec (Option Signature))

/-- The game: a uniform seed, key generation, the adversary with the signing oracle, the verification. -/
noncomputable def gameCore [ShakeTable] (adversary : Adversary) : OracleComp OracleWorld Bool := do
  let seed ← liftM sampleMasterSeed
  let (pk, sk) ← liftM (Seeded.keygenFromSeed seed : OracleComp HashSpec (PublicKey × Seeded.SecretKey))
  let ((forgery, log) : SignedMessage × QueryLog SigningSpec) ←
    (simulateQ (QueryImpl.ofLift OracleWorld
      (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) + signingOracle sk)
      (adversary.main pk)).run
  let verified ← liftM (Concrete.verify pk forgery.message forgery.signature : OracleComp HashSpec Bool)
  return decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery) && verified

/-- The game under the counted random oracle, from an empty cache: the win and the number of hash queries. -/
noncomputable def experiment [ShakeTable] (adversary : Adversary) : ProbComp (Bool × Nat) :=
  (simulateQ countedOracle (gameCore adversary)).run.run' ∅

end Security

end leanSphincs
