module

public import Sphincs.Natural
public import Common.TwoHash.AdvBudget
public import Common.SphincsCost
public import Sphincs.Vcv
public import Sphincs.CrateSim
public import Common.Transport
public import Sphincs.Codec
public import Sphincs.Model
public import FORS

@[expose] public section

/-!
# leanSPHINCS in VCVio's game from the crate's two-hash copy

leanSPHINCS in VCVio's game of the random-permutation model
(`Sphincs.RandomPermutationModel.sufCmaSchemeVcv`) is the crate's two-hash copy
(`FORS.Crate2.scheme`: `FORS.Crate2.keygen`, `FORS.Crate2.sign`, FORS's verifier), Keccak-256 and
SHAKE256 computed over `π` (`Common.TwoHash.SchemeWithTwoHashes.overPermutation` with
`FORS.Crate2.keccakEquiv` and `FORS.Crate2.xofReading`), through the maps of the keys and the
signatures to bytes (`ofModelPublicKeyBytes`, `ofModelSignatureBytes`) and of the forgeries: key
generation (`simulateQ_crateKeygen`), the signer (`simulateQ_crateSign_bytes`) and the verifier
(`simulateQ_verify`) correspond, and so do the winning conditions (`win_eq`), the scheme's with the
model's limit on the signing requests (`limitedScheme`). So that scheme's game is the copy's against
the adversary read through the maps (`Common.SufCma.Transport.forgeryGame_eq_of_scheme`), and,
against an adversary within the limit, the scheme's
(`Common.SufCma.Transport.forgeryGame_winningCondition_congr`).
-/

open OracleComp OracleSpec ENNReal Common Common.SufCma

namespace Sphincs.Model

open FORS.Crate2 (xofReading keccakEquiv)

attribute [local instance] params

/-- The crate's two-hash copy over `π`: Keccak-256 and SHAKE256 computed over the permutation. -/
noncomputable abbrev crateScheme :=
  FORS.Crate2.scheme.overPermutation keccakEquiv xofReading.len xofReading.rd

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

/-- **The crate's signer** over `π` is the statement's, through the map of signatures to bytes. -/
theorem simulateQ_crateSign_bytes (seed : FORS.MasterSeed) (message : FORS.Message) :
    Option.map ofModelSignatureBytes <$> crateScheme.sign seed message =
    RandomPermutationModel.sufCmaSchemeVcv.sign ⟨seed⟩ message := by
  change _ = Option.map SignatureFields.toSignature <$>
    KeyGenerationAndSigning.signFields queryPermutation ⟨seed⟩ message
  rw [← simulateQ_crateSign, Functor.map_map]
  simp only [Option.map_map, ofModelSignatureBytes]
  rfl

/-- **The crate's verifier** over `π` is the statement's, through the maps. -/
theorem simulateQ_crateVerify (publicKey : FORS.PublicKey) (message : FORS.Message)
    (signature : SignatureFields) :
    crateScheme.verify publicKey ⟨message, toModelSignature signature⟩ =
      Verification.verifyFields queryPermutation (ofModelPublicKey publicKey) message signature :=
  (CrateSim.simulateQ_liftH _).trans (simulateQ_verify (ofModelPublicKey publicKey) message signature)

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
      crateScheme.winningCondition log (toModelForgery forgery) := by
  simp only [limitedScheme, crateScheme, Common.TwoHash.SchemeWithTwoHashes.overPermutation,
    FORS.Crate2.scheme, FORS.SigningTranscript.Valid, FORS.SigningTranscript.Contains,
    toModelForgery]
  have hlength := Transport.mapLog_length (Option.map ofModelSignatureBytes) log
  exact decide_eq_decide.mpr (and_congr ⟨hlength.symm.le.trans, hlength.le.trans⟩
    (not_congr (Transport.signerReturnedForgery_mapLog toModelSignatureBytes_ofModelSignatureBytes
      ofModelSignatureBytes_toModelSignatureBytes id log _ _)))

/-! ## The crate's copy over `π`: worst-case costs, read through the maps -/

theorem crate_keygen_cost (seed : FORS.MasterSeed) :
    QueryCostAtMost (crateScheme.generateKeys seed) permutationCallCost
      SphincsCost.KeyGenerationAndSigning.keygenCost := by
  have h : QueryCostAtMost (RandomPermutationModel.sufCmaSchemeVcv.generateKeys ⟨seed⟩) _ _ :=
    isWeightBound_map _ (SphincsCost.KeyGenerationAndSigning.keygen_cost ⟨seed⟩)
  have heq : RandomPermutationModel.sufCmaSchemeVcv.generateKeys ⟨seed⟩ =
      (fun keys ↦ (ofModelPublicKeyBytes keys.1, SecretKey.mk keys.2)) <$>
        crateScheme.generateKeys seed :=
    (simulateQ_crateKeygen seed).symm
  rw [heq] at h
  exact (isQueryBound_map_iff _ _ _ _ _).1 h

theorem crate_sign_cost (seed : FORS.MasterSeed) (message : FORS.Message) :
    QueryCostAtMost (crateScheme.sign seed message) permutationCallCost
      SphincsCost.KeyGenerationAndSigning.signCost := by
  have h := SphincsCost.KeyGenerationAndSigning.signFields_cost ⟨seed⟩ message
  have heq : KeyGenerationAndSigning.signFields queryPermutation ⟨seed⟩ message =
      Option.map ofModelSignature <$> crateScheme.sign seed message :=
    (simulateQ_crateSign seed message).symm
  rw [heq] at h
  exact (isQueryBound_map_iff _ _ _ _ _).1 h

theorem crate_verify_cost (publicKey : FORS.PublicKey) (forgery : FORS.Forgery) :
    QueryCostAtMost (crateScheme.verify publicKey forgery) permutationCallCost
      SphincsCost.Verification.verifyCost := by
  have h := SphincsCost.Verification.verifyFields_cost (ofModelPublicKey publicKey) forgery.message
    (ofModelSignature forgery.signature)
  have hs : toModelSignature (ofModelSignature forgery.signature) = forgery.signature :=
    signatureEquiv.left_inv forgery.signature
  rw [← simulateQ_crateVerify, hs] at h
  exact h

/-- **The crate's copy over `π` at the adversary's own count**, from its two-oracle bound:
`StronglyUnforgeable` with the constant `c + 1`, up to `signatureLimit` signing requests. -/
theorem crateScheme_stronglyUnforgeableAdv {c : ℕ}
    (h : Common.TwoHash.RomBoundAdv xofReading.cut FORS.Crate2.scheme 143 c signatureLimit) :
    StronglyUnforgeable crateScheme signatureLimit (c + 1) 143 :=
  Common.TwoHash.stronglyUnforgeable_of_romBoundAdv keccakEquiv xofReading FORS.Crate2.scheme
    (by norm_num) h crate_keygen_cost (fun seed message ↦ crate_sign_cost seed message)
    crate_verify_cost SphincsCost.total_le

/-! ## VCVio's scheme, through the maps -/

/-- **leanSPHINCS in VCVio's game at the adversary's own count**, from the crate's two-oracle
bound: VCVio's game is the crate's copy's against the mapped adversary, which makes the same calls
of `π` and `π⁻¹` and the same signing requests. -/
theorem stronglyUnforgeableAdv_of_crate {c : ℕ}
    (h : Common.TwoHash.RomBoundAdv xofReading.cut FORS.Crate2.scheme 143 c signatureLimit) :
    StronglyUnforgeable RandomPermutationModel.sufCmaSchemeVcv signatureLimit (c + 1) 143 := by
  intro q main hq hn
  have hgame := Transport.forgeryGame_eq_of_scheme crateScheme limitedScheme SecretKey.mk
    ofModelPublicKeyBytes SecretKey.mk (Option.map ofModelSignatureBytes) toModelForgery rfl
    (fun seed ↦ (simulateQ_crateKeygen seed).symm)
    (fun seed message ↦ (simulateQ_crateSign_bytes seed message).symm)
    (fun publicKey forgery ↦ (Verification.verify_toPublicKey queryPermutation
      (ofModelPublicKey publicKey) forgery.message forgery.signature).trans
      (simulateQ_crateVerify publicKey forgery.message forgery.signature.fields).symm)
    win_eq main
  have key := crateScheme_stronglyUnforgeableAdv h q
    (Transport.mapAdversary ofModelPublicKeyBytes (Option.map ofModelSignatureBytes) toModelForgery
      main)
    (fun pk ↦ Transport.mapAdversary_cost ofModelPublicKeyBytes (Option.map ofModelSignatureBytes)
      toModelForgery main _ pk (hq (ofModelPublicKeyBytes pk)))
    (fun pk ↦ Transport.mapAdversary_cost ofModelPublicKeyBytes (Option.map ofModelSignatureBytes)
      toModelForgery main _ pk (hn (ofModelPublicKeyBytes pk)))
  have hlimit := Transport.forgeryGame_winningCondition_congr RandomPermutationModel.sufCmaSchemeVcv
    limitedScheme.winningCondition (fun log forgery hlen ↦ by
      simp [limitedScheme, RandomPermutationModel.sufCmaSchemeVcv, hlen]) main hn
  rw [← hgame] at key
  rw [← hlimit]
  exact key

/-- A larger constant is a weaker bound. -/
theorem stronglyUnforgeable_mono_slack {Seed PK SK Req Resp F : Type}
    {scheme : Scheme Seed PK SK Req Resp F} {maxSignings slack slack' bits : ℕ}
    (h : StronglyUnforgeable scheme maxSignings slack bits) (hle : slack ≤ slack') :
    StronglyUnforgeable scheme maxSignings slack' bits := by
  intro q main hq hn
  refine (h q main hq hn).trans ?_
  gcongr

end Sphincs.Model

@[expose] public section

/-!
# leanSPHINCS in the random-permutation model

**The end theorem, from the two-oracle bound.** `Sphincs.leanSphincsStronglyUnforgeable_of` proves
`Sphincs.LeanSphincsStronglyUnforgeable` (`Statement/LeanSphincs.lean`) from `CrateRomBound`: in
the random-oracle model with two independent oracles, Keccak-256 and SHAKE256 (one long answer per
input, a call reading its kind's bytes), the crate's two-hash copy (`FORS.Crate2.scheme`) is forged
with probability at most `(q + 297956) / 2^143` by an adversary that itself makes at most `q` calls
of either oracle and at most `1,182,000,000` signing requests. The route: that bound, to the
random-permutation model by `Common.TwoHash.stronglyUnforgeable_of_romBoundAdv` (Keccak-256 and
SHAKE256 one sponge over `π`, the indifferentiability term one unit more), to VCVio's game of the
statement's scheme through the maps (`Sphincs.Model.stronglyUnforgeableAdv_of_crate`), and to the
statement's game, VCVio's once read in VCVio (`leanSphincsStronglyUnforgeable_iff_vcv`).
-/

namespace Sphincs

open FORS.Crate2 (xofReading)

/-- **The crate's two-oracle bound**: in the random-oracle model with Keccak-256 and SHAKE256, an
adversary that itself makes at most `q` calls of either and at most `1,182,000,000` signing requests
forges the crate's two-hash copy with probability at most `(q + 297956) / 2^143`. -/
def CrateRomBound : Prop :=
  letI := Model.params
  Common.TwoHash.RomBoundAdv xofReading.cut FORS.Crate2.scheme 143 297956 signatureLimit

/-- The proof's constant fits the statement's. -/
example : 297956 + 1 ≤ securitySlack := by decide

/-- **leanSPHINCS is strongly unforgeable in the random-permutation model, in VCVio**, from the
crate's two-oracle bound. -/
theorem leanSphincsStronglyUnforgeableVcv_of (h : CrateRomBound) :
    LeanSphincsStronglyUnforgeableVcv :=
  Model.stronglyUnforgeable_mono_slack (Model.stronglyUnforgeableAdv_of_crate h) (by decide)

/-- **leanSPHINCS is strongly unforgeable in the random-permutation model**, from the crate's
two-oracle bound: `leanSphincsStronglyUnforgeableVcv_of` carried to the statement's model. -/
theorem leanSphincsStronglyUnforgeable_of (h : CrateRomBound) : LeanSphincsStronglyUnforgeable :=
  leanSphincsStronglyUnforgeable_iff_vcv.mpr (leanSphincsStronglyUnforgeableVcv_of h)

theorem leanSphincsStronglyUnforgeable : LeanSphincsStronglyUnforgeable :=
  leanSphincsStronglyUnforgeable_of FORS.Crate2.romBoundAdv

end Sphincs
