module

public import Common.SufCma
public import Common.WithHash

/-!
# leanXMSS in the SUF-CMA game in VCVio

leanXMSS in `Common.SufCma`'s game, its secret key uniform in VCVio (`sampleSecretKeyVcv`), and its
end statement over it (`LeanXmssStronglyUnforgeableVcv`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanXmss

open HashSig

/-- The signing oracle answers a request with a signature, or `none` if the signer fails. -/
abbrev SigningOracleSpec := SigningRequest →ₒ Option Signature

namespace SigningTranscript

/-- `NoLeafIndexReused` on VCVio's log. -/
abbrev NoLeafIndexReusedVcv (log : QueryLog SigningOracleSpec) : Prop :=
  (log.map fun entry => entry.1.leafIndex).Nodup

end SigningTranscript

namespace RandomPermutationModel

open Common Common.SufCma

/-- `sufCmaScheme` in VCVio's game. -/
noncomputable def sufCmaSchemeVcv :
    Scheme SecretKey PublicKey SecretKey SigningRequest (Option Signature) Forgery where
  sampleSeed := sampleSecretKeyVcv
  generateKeys secretKey :=
    (·, secretKey) <$> KeyGenerationAndSigning.keygen queryPermutation secretKey
  sign sk request :=
    KeyGenerationAndSigning.sign queryPermutation sk request.leafIndex request.message
  verify pk forgery := Verification.verify queryPermutation pk forgery.message forgery.signature
  winningCondition log forgery :=
    decide (SigningTranscript.NoLeafIndexReusedVcv log ∧
      ¬SignerReturnedForgery SigningRequest.message log forgery.message forgery.signature)

/-- `LeanXmssStronglyUnforgeable` in VCVio: its game and the bound `(q + 2^32) / 2^143` in
`ℝ≥0∞`. -/
abbrev LeanXmssStronglyUnforgeableVcv : Prop :=
  StronglyUnforgeable sufCmaSchemeVcv lifetime securitySlack 143

/-- Direct-query security of the same key with the game and probability evaluated in VCVio. -/
abbrev DirectQuerySecurityVcv : Prop :=
  ∀ (q : Nat) (a : PublicKey → OracleComp (RandomPermutationOracles + SigningOracleSpec) Forgery),
    (∀ pk, QueryCostAtMost (a pk) adversaryPermutationCost q) →
      Pr{let b ← runWithRandomPermutation (forgeryGame sufCmaSchemeVcv a)}[b = true] ≤
        ENNReal.ofReal (directForgeryBound q)

end RandomPermutationModel

end LeanXmss

end
