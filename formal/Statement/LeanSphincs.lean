module

public import Statement.LeanSphincsScheme
public import Statement.SufCma

/-!
# leanSPHINCS: the SUF-CMA game and the end statement

The SUF-CMA game of `Statement/SufCma.lean` with leanSPHINCS's signer
(`Statement/LeanSphincsScheme.lean`) and a uniform secret key.
The end statement `Sphincs.LeanSphincsStronglyUnforgeable` is proved by
`Sphincs.leanSphincsStronglyUnforgeable` (`lean_sphincs`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace Sphincs

open HashSig

/-- A uniform secret key. -/
noncomputable def sampleSecretKey : ProbComp SecretKey :=
  SecretKey.mk <$> ($ᵗ Vector UInt8 32)

/-! ## Forgeries -/

structure Forgery where
  message : Message
  signature : Signature
deriving DecidableEq

/-! ## Security in the random-permutation model -/

namespace RandomPermutationModel

open Common Common.SufCma

/-- leanSPHINCS in the generic SUF-CMA game, over `π` (`queryPermutation`): a uniform secret key,
its public key, the deterministic signer, the verifier, and the winning condition: a forgery the
signer did not return (`SignerReturnedForgery`). The signature limit is the end statement's bound on
the signing requests. -/
noncomputable def sufCmaScheme :
    Scheme SecretKey PublicKey SecretKey Message (Option Signature) Forgery where
  sampleSeed := sampleSecretKey
  generateKeys secretKey :=
    (·, secretKey) <$> KeyGenerationAndSigning.keygen queryPermutation secretKey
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
Keys, messages and signatures are bytes, the secret key uniform: a forgery may be any
`signatureByteCount = 7740` bytes the signer did not return for its message. Proved by
`Sphincs.leanSphincsStronglyUnforgeable`. A key past its signature limit, which the signer does not
count, is not covered: keeping within it is the key holder's duty. -/
abbrev LeanSphincsStronglyUnforgeable : Prop :=
  StronglyUnforgeable RandomPermutationModel.sufCmaScheme signatureLimit securitySlack 127

end EndStatement

end Sphincs

end
