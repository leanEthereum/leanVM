module

public import Sphincs.ModelRpm
public import Sphincs.Vcv
public import Sphincs.CrateSim
public import Common.Transport
public import Sphincs.Codec

@[expose] public section

/-!
# leanSPHINCS in VCVio's game from the crate's copy

leanSPHINCS in VCVio's game of the random-permutation model
(`Sphincs.RandomPermutationModel.sufCmaSchemeVcv`) is the crate's copy in the model's hash monad
(`Sphincs.Model.crateScheme`: `FORS.Crate.keygen`, `FORS.Crate.sign`, FORS's verifier), each hash
query answered by Keccak-256 over `π`, through the maps of the keys and the signatures to bytes
(`ofModelPublicKeyBytes`, `ofModelSignatureBytes`) and of the forgeries: key generation
(`simulateQ_crateKeygen`), the signer (`simulateQ_crateSign_bytes`) and the verifier
(`simulateQ_verify`) correspond, and so do the winning conditions (`win_eq`), the scheme's with
the model's limit on the signing requests
(`limitedScheme`). So that scheme's game is the crate's copy's against the adversary read through
the maps (`Common.SufCma.Transport.forgeryGame_eq`), and, against an adversary within the limit, the
scheme's (`Common.SufCma.Transport.forgeryGame_winningCondition_congr`), which
`Sphincs/AdvRpm.lean` uses.
-/

open OracleComp OracleSpec ENNReal Common Common.SufCma

namespace Sphincs.Model

attribute [local instance] params

/-- A model signature as the statement's: its fields' bytes. -/
def ofModelSignatureBytes : FORS.Signature → Signature :=
  SignatureFields.toSignature ∘ ofModelSignature

/-- The statement's signature as the model's: through its fields. -/
def toModelSignatureBytes (signature : Signature) : FORS.Signature :=
  toModelSignature signature.fields

/-- A model signature's bytes read back as the model's give it back. -/
theorem toModelSignatureBytes_ofModelSignatureBytes (signature : FORS.Signature) :
    toModelSignatureBytes (ofModelSignatureBytes signature) = signature := by
  rw [toModelSignatureBytes, ofModelSignatureBytes, Function.comp_apply,
    SignatureFields.toSignature_fields]
  exact signatureEquiv.left_inv signature

/-- A signature read as the model's and written back as bytes gives it back. -/
theorem ofModelSignatureBytes_toModelSignatureBytes (signature : Signature) :
    ofModelSignatureBytes (toModelSignatureBytes signature) = signature := by
  rw [toModelSignatureBytes, ofModelSignatureBytes, Function.comp_apply,
    show ofModelSignature (toModelSignature signature.fields) = signature.fields from
      signatureEquiv.right_inv _]
  exact Signature.fields_toSignature signature

/-- **The crate's signer**, its queries answered by Keccak-256 over `π`, is the statement's,
through the map of signatures to bytes. -/
theorem simulateQ_crateSign_bytes (seed : FORS.MasterSeed) (message : FORS.Message) :
    Option.map ofModelSignatureBytes <$> simulateQ schemeHashOverPermutation
      (FORS.Crate.sign seed message : OracleComp FORS.HashSpec _) =
    RandomPermutationModel.sufCmaSchemeVcv.sign ⟨seed⟩ message := by
  change _ = Option.map SignatureFields.toSignature <$>
    KeyGenerationAndSigning.signFields queryPermutation ⟨seed⟩ message
  rw [← simulateQ_crateSign, Functor.map_map]
  simp only [Option.map_map, ofModelSignatureBytes]

/-- A statement forgery as the model's: its signature's fields. -/
def toModelForgery (forgery : Forgery) : FORS.Forgery :=
  ⟨forgery.message, toModelSignatureBytes forgery.signature⟩

/-- VCVio's scheme with the model's winning condition: a forgery the signer did not return, in a
log of at most `signatureLimit` requests (`FORS.SigningTranscript.Valid`). Against an adversary of
at most `signatureLimit` requests it is VCVio's game
(`Transport.forgeryGame_winningCondition_congr`). -/
noncomputable def limitedScheme :=
  { RandomPermutationModel.sufCmaSchemeVcv with
    winningCondition := fun log forgery ↦
      decide (log.length ≤ signatureLimit ∧
        ¬SignerReturnedForgery id log forgery.message forgery.signature) }

/-- **The same winning condition**, the log read through the signatures' map. -/
theorem win_eq (log : QueryLog (FORS.Message →ₒ Option FORS.Signature)) (forgery : Forgery) :
    limitedScheme.winningCondition
        (Transport.mapLog (Option.map ofModelSignatureBytes) log) forgery =
      crateScheme.win log (toModelForgery forgery) := by
  simp only [limitedScheme, crateScheme, modelScheme, FORS.SigningTranscript.Valid,
    FORS.SigningTranscript.Contains, toModelForgery]
  have hlength := Transport.mapLog_length (Option.map ofModelSignatureBytes) log
  exact decide_eq_decide.mpr (and_congr ⟨hlength.symm.le.trans, hlength.le.trans⟩
    (not_congr (Transport.signerReturnedForgery_mapLog toModelSignatureBytes_ofModelSignatureBytes
      ofModelSignatureBytes_toModelSignatureBytes id log _ _)))

end Sphincs.Model
