module

public import Common.SufCma
public import Statement.LeanSphincs

/-!
# leanSPHINCS in the SUF-CMA game in VCVio

leanSPHINCS with a profile in `Common.SufCma`'s game, its secret key uniform in VCVio
(`sampleSecretKeyVcv`), and its end statement over it (`LeanSphincsStronglyUnforgeableVcv`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Sphincs

open HashSig (Message)

/-- A uniform secret key, in VCVio. -/
noncomputable def sampleSecretKeyVcv : ProbComp SecretKey :=
  SecretKey.mk <$> ($ᵗ Vector UInt8 32)

namespace RandomPermutationModel

open Common Common.SufCma

/-- `sufCmaScheme` in VCVio's game. -/
noncomputable def sufCmaSchemeVcv (profile : Profile) :
    Scheme SecretKey PublicKey SigningKey Message (Option Signature) Forgery where
  sampleSeed := sampleSecretKeyVcv
  generateKeys secretKey := keygen queryPermutation secretKey profile
  sign key message := sign queryPermutation key message
  verify pk forgery := verify queryPermutation pk forgery.message forgery.signature
  winningCondition log forgery :=
    decide (¬SignerReturnedForgery id log forgery.message forgery.signature)

end RandomPermutationModel

/-- `LeanSphincsStronglyUnforgeable` in VCVio: its game and the bound `(q + 815) / 2^143` in
`ℝ≥0∞`. -/
abbrev LeanSphincsStronglyUnforgeableVcv (profile : Profile) : Prop :=
  Common.SufCma.StronglyUnforgeable (RandomPermutationModel.sufCmaSchemeVcv profile)
    profile.signatureLimit securitySlack 143

end Sphincs

end
