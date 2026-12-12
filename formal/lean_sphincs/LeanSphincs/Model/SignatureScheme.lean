module

public import LeanSphincs.Model.RandomPermutationModel

/-!
# A signature scheme

The syntax of a signature scheme in the random permutation model: its algorithms are computations
over the model's oracles (coins, `π` and `π⁻¹`).
-/

@[expose] public section

open OracleComp OracleSpec

namespace leanSphincs.Model

/-- A signature scheme over the model's oracles: a seed sampler, key generation from a seed, the
signer of a message, which returns a signature or nothing (it may give up), and the verifier of a
message and a signature. -/
structure SignatureScheme (Seed PublicKey SecretKey Message Signature : Type) where
  sampleSeed : ProbComp Seed
  generateKeys : Seed → OracleComp RandomPermutationOracles (PublicKey × SecretKey)
  sign : SecretKey → Message → OracleComp RandomPermutationOracles (Option Signature)
  verify : PublicKey → Message → Signature → OracleComp RandomPermutationOracles Bool

end leanSphincs.Model

end
