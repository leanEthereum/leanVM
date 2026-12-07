module

public import Common.SufCma
public import Statement.LeanSphincs

/-!
# leanSPHINCS in the SUF-CMA game in VCVio

leanSPHINCS in `Common.SufCma`'s game, its secret key uniform in VCVio (`sampleSecretKeyVcv`), and
its end statement over it (`LeanSphincsStronglyUnforgeableVcv`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Sphincs

open HashSig

/-- A uniform secret key, in VCVio. -/
noncomputable def sampleSecretKeyVcv : ProbComp SecretKey :=
  SecretKey.mk <$> ($ᵗ Vector UInt8 32)

namespace RandomPermutationModel

open Common Common.SufCma

/-- `sufCmaScheme` in VCVio's game. -/
noncomputable def sufCmaSchemeVcv :
    Scheme SecretKey PublicKey SecretKey Message (Option Signature) Forgery where
  sampleSeed := sampleSecretKeyVcv
  generateKeys secretKey :=
    (·, secretKey) <$> KeyGenerationAndSigning.keygen queryPermutation secretKey
  sign sk message := KeyGenerationAndSigning.sign queryPermutation sk message
  verify pk forgery := Verification.verify queryPermutation pk forgery.message forgery.signature
  winningCondition log forgery :=
    decide (¬SignerReturnedForgery id log forgery.message forgery.signature)

end RandomPermutationModel

/-- `LeanSphincsStronglyUnforgeable` in VCVio: its game and the bound `(q + 2^19) · 2^-127` in
`ℝ≥0∞`. -/
abbrev LeanSphincsStronglyUnforgeableVcv : Prop :=
  Common.SufCma.StronglyUnforgeable RandomPermutationModel.sufCmaSchemeVcv signatureLimit
    securitySlack 127

end Sphincs

end
