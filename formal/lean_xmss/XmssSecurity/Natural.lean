module

public import LeanXmss.Naturality
import Common.SchemeNaturality
public import Common.SufCmaRpm
public import LeanXmss.Vcv

/-!
# leanXMSS through a monad morphism, and its game read in VCVio

leanXMSS's algorithms are written over a permutation `π` in any monad (`Statement/LeanXmss.lean`).
A monad morphism `φ` carries each over `π` to the same algorithm over `φ ∘ π` (`keygen_natural`,
`sign_natural`, `verify_natural`), from the shared combinators' (`Common.SchemeNaturality`). Read
in VCVio (`Rpm.toOracleComp`), the statement's scheme over the model's `π` is therefore VCVio's over
VCVio's `π`, its secret key VCVio's uniform one and its winning condition the same on the
transcript read as pairs: what `Rpm.SufCma.stronglyUnforgeable_iff_vcv` asks
(`XmssSecurity.leanXmssStronglyUnforgeable_iff_vcv`).
-/

@[expose] public section

namespace LeanXmss

open HashSig HashSig.OverPermutation
open LeanVM.Semantics (KeccakState)



/-! ## The statement's scheme read in VCVio -/

namespace RandomPermutationModel

open Rpm

theorem toProbComp_sampleSecretKey : sampleSecretKey.toProbComp =ᵈ sampleSecretKeyVcv := by
  rw [sampleSecretKey, Coins.toProbComp_map, sampleSecretKeyVcv]
  exact (SufCma.uniformBytes_evalDistEq 32).map _

theorem toOracleComp_generateKeys (secretKey : SecretKey) :
    toOracleComp (sufCmaScheme.generateKeys secretKey) =
      sufCmaSchemeVcv.generateKeys secretKey := by
  simp only [sufCmaScheme, sufCmaSchemeVcv, toOracleComp_map]
  rw [KeyGenerationAndSigning.keygen_natural (fun x ↦ toOracleComp x) toOracleComp_pure
    toOracleComp_bind]
  simp only [toOracleComp_queryPermutation]

theorem toOracleComp_sign (secretKey : SecretKey) (request : SigningRequest) :
    toOracleComp (sufCmaScheme.sign secretKey request) =
      sufCmaSchemeVcv.sign secretKey request := by
  simp only [sufCmaScheme, sufCmaSchemeVcv]
  rw [KeyGenerationAndSigning.sign_natural (fun x ↦ toOracleComp x) toOracleComp_pure
    toOracleComp_bind]
  simp only [toOracleComp_queryPermutation]

theorem toOracleComp_verify (publicKey : PublicKey) (forgery : Forgery) :
    toOracleComp (sufCmaScheme.verify publicKey forgery) =
      sufCmaSchemeVcv.verify publicKey forgery := by
  simp only [sufCmaScheme, sufCmaSchemeVcv]
  rw [Verification.verify_natural (fun x ↦ toOracleComp x) toOracleComp_pure toOracleComp_bind]
  simp only [toOracleComp_queryPermutation]

theorem sufCmaScheme_winningCondition
    (log : OracleSpec.QueryLog (SigningRequest →ₒ Option Signature)) (forgery : Forgery) :
    sufCmaScheme.winningCondition (log.map SufCma.logEntry) forgery =
      sufCmaSchemeVcv.winningCondition log forgery := by
  have h : SufCma.SignerReturnedForgery SigningRequest.message (log.map SufCma.logEntry)
      forgery.message forgery.signature ↔
        Common.SufCma.SignerReturnedForgery SigningRequest.message log forgery.message
          forgery.signature := by
    simp [SufCma.SignerReturnedForgery, Common.SufCma.SignerReturnedForgery, SufCma.logEntry]
  have hreused : SigningTranscript.NoLeafIndexReused (log.map SufCma.logEntry) ↔
      SigningTranscript.NoLeafIndexReusedVcv log := by
    simp [SigningTranscript.NoLeafIndexReused, SigningTranscript.NoLeafIndexReusedVcv,
      List.map_map, Function.comp_def, SufCma.logEntry]
  simp only [sufCmaScheme, sufCmaSchemeVcv]
  exact decide_eq_decide.mpr (and_congr hreused (not_congr h))

end RandomPermutationModel

end LeanXmss

namespace XmssSecurity

open LeanXmss.RandomPermutationModel in
/-- **The statement's leanXMSS security is VCVio's** (`LeanXmssStronglyUnforgeableVcv`), the same
statement in the two models. -/
theorem leanXmssStronglyUnforgeable_iff_vcv :
    LeanXmssStronglyUnforgeable ↔ LeanXmssStronglyUnforgeableVcv :=
  Rpm.SufCma.stronglyUnforgeable_iff_vcv _ _ toProbComp_sampleSecretKey toOracleComp_generateKeys
    toOracleComp_sign toOracleComp_verify sufCmaScheme_winningCondition _ _ _

end XmssSecurity

end
