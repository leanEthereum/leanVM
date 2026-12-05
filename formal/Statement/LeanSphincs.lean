module

public import Statement.LeanSphincsScheme
public import Statement.SufCma

/-!
# leanSPHINCS: the SUF-CMA game and the end statement

The SUF-CMA game of `Statement/SufCma.lean` with leanSPHINCS's signer
(`Statement/LeanSphincsScheme.lean`).
The end statement `Sphincs.LeanSphincsStronglyUnforgeable` is proved by
`Sphincs.leanSphincsStronglyUnforgeable` (`lean_sphincs`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace Sphincs

open HashSig

/-! ## Forgeries -/

structure Forgery where
  message : Message
  signature : Signature
deriving DecidableEq

/-! ## Security in the random-permutation model -/

namespace RandomPermutationModel

open Common Common.SufCma

/-- leanSPHINCS in the generic SUF-CMA game, over `π` (`queryPermutation`): the seed `SK.seed`, key
generation, the deterministic signer, the verifier, and the winning condition: a forgery the signer
did not return (`SignerReturnedForgery`). The signature limit is the end statement's bound on the
signing requests. -/
noncomputable def sufCmaScheme :
    Scheme MasterSeed PublicKey SecretKey Message (Option Signature) Forgery where
  sampleSeed := sampleMasterSeed
  generateKeys := KeyGenerationAndSigning.keygenFromSeed queryPermutation
  sign sk message := KeyGenerationAndSigning.sign queryPermutation sk message
  verify pk forgery := Verification.verify queryPermutation pk forgery.message forgery.signature
  winningCondition log forgery :=
    decide (¬SignerReturnedForgery id log forgery.message forgery.signature)

end RandomPermutationModel

/-! ### The end statement -/

section EndStatement

open Common.SufCma

/-- The additive constant of leanSPHINCS's bound, in units of `2^-127`. -/
def securitySlack : Nat := 2 ^ 19

/-- **leanSPHINCS in the random-permutation model**: an adversary that itself makes at most `q`
calls of `π` and `π⁻¹` and at most `N = 1,182,000,000` signing requests forges with probability at
most `(q + 2^19) · 2^-127` (`StronglyUnforgeable` at 127 bits). The signer's hashing, its WOTS+C
counter search included, key generation and the forgery's verification are not charged to `q`.
Proved by `Sphincs.leanSphincsStronglyUnforgeable`. A key past its signature limit, which the signer
does not count, is not covered: keeping within it is the key holder's duty. -/
abbrev LeanSphincsStronglyUnforgeable : Prop :=
  StronglyUnforgeable RandomPermutationModel.sufCmaScheme signatureLimit securitySlack 127

end EndStatement

end Sphincs

end
