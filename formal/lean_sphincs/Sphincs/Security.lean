module

public import Sphincs.Natural
public import FORS
public import FORS.ScanSigner.Scan
public import Common.AdvBudget
public import Common.SphincsCost
public import FORS.LazyRun.PreparedEncodings
public import Common.StaticSwap
public import Mathlib.Data.Set.Finite.List
public import Sphincs.Vcv
public import Sphincs.CrateSim
public import Common.Transport
public import Sphincs.Codec
public import Sphincs.Model

@[expose] public section

/-!
# FORS's model and the crate's signer in the generic SUF-CMA game

FORS's model of the scheme (`FORS.Seeded.keygen`, `FORS.Seeded.sign`: a landing call, sibling
subtrees, the verifier's recomputation of each layer's root) is the generic SUF-CMA game of `common`
(`modelScheme`, `experiment_eq`). The statement's key generation and signer are the crate's
(`sign`: the key expanded, the top tree rebuilt, every tree built level by level), not the
model's call for call; their copy in the model's hash monad is `FORS.Crate.keygen` /
`FORS.Crate.sign` (`crateScheme`, the seed as the secret key). On every answer function the crate's
copy gives the model's public key and signatures (`FORS.Crate.eval_keygen`, `eval_sign`), and both query only
inputs of at most 2084 bytes (`Sphincs.Queries`): `staticSwap`, which the bound below uses to
move the model's bound to the crate's copy.
-/

open OracleComp OracleSpec ENNReal Common Common.SufCma

namespace Sphincs.Model

attribute [local instance] params

/- A weight bound of a concrete game must not be unfolded: it recurses through the whole game. -/
attribute [local irreducible] QueryCostAtMost

/-- FORS's model in the generic SUF-CMA game: the seed, key generation, the deterministic
signer, the verifier, and the winning condition (`FORS.SigningTranscript`). -/
noncomputable def modelScheme :
    SchemeWithHash FORS.MasterSeed FORS.PublicKey FORS.Seeded.SecretKey FORS.Message
      (Option FORS.Signature) FORS.Forgery where
  sample := FORS.sampleMasterSeed
  keygen := FORS.Seeded.keygen
  sign sk message := (FORS.Seeded.sign sk message : OracleComp FORS.HashSpec _)
  verify pk forgery :=
    FORS.Concrete.verify (m := OracleComp FORS.HashSpec) pk forgery.message forgery.signature
  win log forgery :=
    decide (FORS.SigningTranscript.Valid log ∧ ¬FORS.SigningTranscript.Contains log forgery)

/-- The model's ROM experiment is the generic one. -/
theorem experiment_eq
    (main : FORS.PublicKey → OracleComp (World + (FORS.Message →ₒ Option FORS.Signature))
      FORS.Forgery) :
    FORS.Security.experiment ⟨main⟩ = romExperiment modelScheme main := by
  have h : FORS.Security.countedOracle = countedImpl := by
    unfold FORS.Security.countedOracle countedImpl
    congr 1
  unfold FORS.Security.experiment romExperiment
  rw [h]
  rfl

/-- The crate's key generation and signer in the generic SUF-CMA game, the seed `SK.seed` as the
secret key (`FORS.Crate.keygen`, `FORS.Crate.sign`); the model's verifier and winning condition. -/
noncomputable def crateScheme :
    SchemeWithHash FORS.MasterSeed FORS.PublicKey FORS.MasterSeed FORS.Message
      (Option FORS.Signature) FORS.Forgery where
  sample := FORS.sampleMasterSeed
  keygen seed := (FORS.Crate.keygen seed : OracleComp FORS.HashSpec _)
  sign seed message := (FORS.Crate.sign seed message : OracleComp FORS.HashSpec _)
  verify := modelScheme.verify
  win := modelScheme.win

/-- **The crate's signer for the model's**: the same public key and signatures on every answer
function (`LazyRun/PreparedEncodings.lean`). -/
noncomputable def staticSwap : StaticSwap modelScheme crateScheme where
  keep := id
  sample_eq := rfl
  verify_eq := rfl
  win_eq := rfl
  keygen_eval f seed := by
    simp only [modelScheme, crateScheme, id]
    exact FORS.Crate.eval_keygen f seed
  sign_eval f seed message := by
    simp only [modelScheme, crateScheme, id]
    exact FORS.Crate.eval_sign f seed message

end Sphincs.Model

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
the bounds below use.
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

@[expose] public section

/-!
# The honest algorithms query a finite part of the random oracle

The honest part of the random oracle that `Common.SufCma.StaticSwap` samples in advance: the
inputs of at most `FORS.Security.Short.bound = 2084` bytes (`Honest`, a finite set). Key generation
and the signer of FORS's model (`FORS.Seeded.keygen`, `FORS.Seeded.sign`) and of the crate
(`FORS.Crate.keygen`, `FORS.Crate.sign`) only query it (`queriesIn_*`), from FORS's short-input
facts (`FORS.Security.Short.Only`; the crate's in `LazyRun/PreparedEncodings.lean`).
-/

open OracleComp OracleSpec Common.SufCma

namespace Sphincs.Queries

/-- The honest inputs: at most `2084` bytes. -/
def Honest (input : List UInt8) : Prop := input.length ≤ FORS.Security.Short.bound

instance : DecidablePred Honest := fun input =>
  inferInstanceAs (Decidable (input.length ≤ FORS.Security.Short.bound))

noncomputable instance : Fintype {input // Honest input} :=
  Set.Finite.fintype (s := {input : List UInt8 | input.length ≤ FORS.Security.Short.bound})
    (List.finite_length_le UInt8 _)

variable [FORS.Params]

/-- A computation of FORS's hash monad whose queries are short only queries honest inputs. -/
theorem queriesIn_of_only {α : Type} (X : OracleComp FORS.HashSpec α)
    (h : FORS.Security.Short.Only X) : QueriesIn Honest (X : OracleComp SchemeHashSpec α) := by
  induction X using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind t k ih =>
      rw [FORS.Security.Short.Only, isQueryBoundP_query_bind_iff] at h
      have hs : FORS.Security.Short.IsShort t := by
        rcases h.1 with h1 | h1
        · exact not_not.mp h1
        · omega
      refine ⟨hs, fun u => ih u ?_⟩
      have := h.2 u
      rwa [ite_eq_right (not_not.mpr hs)] at this

theorem queriesIn_seededKeygen (seed : FORS.MasterSeed) :
    QueriesIn Honest ((FORS.Seeded.keygen seed : OracleComp FORS.HashSpec _) :
      OracleComp SchemeHashSpec _) :=
  queriesIn_of_only _ (FORS.Security.Short.Seeded.Only.keygen seed)

theorem queriesIn_seededSign (sk : FORS.Seeded.SecretKey) (message : FORS.Message) :
    QueriesIn Honest ((FORS.Seeded.sign sk message : OracleComp FORS.HashSpec _) :
      OracleComp SchemeHashSpec _) :=
  queriesIn_of_only _ (FORS.Security.Det.Only.seededSign sk message)

theorem queriesIn_crateKeygen (seed : FORS.MasterSeed) :
    QueriesIn Honest ((FORS.Crate.keygen seed : OracleComp FORS.HashSpec _) :
      OracleComp SchemeHashSpec _) :=
  queriesIn_of_only _ (FORS.Crate.Only.keygen seed)

theorem queriesIn_crateSign (seed : FORS.MasterSeed) (message : FORS.Message) :
    QueriesIn Honest ((FORS.Crate.sign seed message : OracleComp FORS.HashSpec _) :
      OracleComp SchemeHashSpec _) :=
  queriesIn_of_only _ (FORS.Crate.Only.sign seed message)

end Sphincs.Queries

@[expose] public section

/-!
# leanSPHINCS at the adversary's own count, in the random-permutation model

From FORS's model at the adversary's own count (`AdvBound c`: an adversary of `FORS.Security`
that itself makes at most `q` hash calls on every path forges with probability at most
`(q + c) / 2^127`; key generation, the signer and the final verification are not charged), the
route is the leanXMSS one (`XmssSecurity/Rpm.lean`):

* the model's experiment is the generic one (`experiment_eq`), so `AdvBound c` is
  `Common.SufCma.RomBoundAdv` for the model's scheme (`modelScheme_romBoundAdv`);
* the crate's copy wins as often (`Common.SufCma.StaticSwap.romBoundAdv`, the swap above): `crateScheme_romBoundAdv`;
* `Common.SufCma.stronglyUnforgeable_of_romBoundAdv` moves it to the random-permutation model, the
  worst-case permutation calls of key generation, the signer and the verifier
  (`Common.SphincsCost`, stated for the statement's algorithms and read back on the crate's copy
  through the maps, `crate_keygen_cost`, `crate_sign_cost`, `crate_verify_cost`) keeping the
  indifferentiability term below one unit: `crateScheme_stronglyUnforgeableAdv`;
* VCVio's game of the scheme is the crate's copy's against the adversary read through the maps
  (`Transport.forgeryGame_eq`), which neither adds a call of `π` or `π⁻¹` nor a signing request
  (`Transport.mapAdversary_cost`): `stronglyUnforgeableAdv_of_model`.
-/

open OracleComp OracleSpec ENNReal Common Common.SufCma

namespace Sphincs.Model

attribute [local instance] params

/-- **FORS's model at the adversary's own count**, at 127 bits with the constant `c`: every
adversary that itself makes at most `q` hash calls on every path, whatever the answers
(`FORS.Security.AdvCount.AdvHash`: a call of `H`; coins and signing requests free), forges with
probability at most `(q + c) / 2^127`. -/
def AdvBound (c : ℕ) : Prop :=
  ∀ (adversary : FORS.Security.Adversary) (q : ℕ),
    (∀ pk, (adversary.main pk).IsQueryBoundP FORS.Security.AdvCount.AdvHash q) →
      FORS.Security.forgeAdvantage adversary ≤ ((q : ℝ≥0∞) + c) / ((2 ^ 127 : ℕ) : ℝ≥0∞)

/-- **The model's bound in the form of `Common.SufCma.RomBoundAdv`**, at any number of signing
requests (FORS's game loses past its signature limit). -/
theorem modelScheme_romBoundAdv {c : ℕ} (h : AdvBound c) (maxRequests : ℕ) :
    RomBoundAdv modelScheme 127 c maxRequests := by
  intro q main hq _
  rw [← experiment_eq]
  exact h ⟨main⟩ q fun pk ↦ isQueryBoundP_of_costAtMost _ advHashCalls
    (by rintro ((_ | _) | _) <;> rfl) (hq pk)

/-- **The crate's copy at the adversary's own count**, from the model's. -/
theorem crateScheme_romBoundAdv {c : ℕ} (h : AdvBound c) (maxRequests : ℕ) :
    RomBoundAdv crateScheme 127 c maxRequests :=
  StaticSwap.romBoundAdv staticSwap Queries.Honest Queries.queriesIn_seededKeygen
    Queries.queriesIn_crateKeygen Queries.queriesIn_seededSign Queries.queriesIn_crateSign
    (modelScheme_romBoundAdv h maxRequests)

/-! ## The crate's copy over `π`: worst-case costs, read through the maps -/

theorem crate_keygen_cost (seed : FORS.MasterSeed) :
    QueryCostAtMost (crateScheme.overPermutation.generateKeys seed) permutationCallCost
      SphincsCost.KeyGenerationAndSigning.keygenCost := by
  have h : QueryCostAtMost (RandomPermutationModel.sufCmaSchemeVcv.generateKeys ⟨seed⟩) _ _ :=
    isWeightBound_map _ (SphincsCost.KeyGenerationAndSigning.keygen_cost ⟨seed⟩)
  have heq : RandomPermutationModel.sufCmaSchemeVcv.generateKeys ⟨seed⟩ =
      (fun keys ↦ (ofModelPublicKeyBytes keys.1, SecretKey.mk keys.2)) <$>
        crateScheme.overPermutation.generateKeys seed :=
    (simulateQ_crateKeygen seed).symm
  rw [heq] at h
  exact (isQueryBound_map_iff _ _ _ _ _).1 h

theorem crate_sign_cost (seed : FORS.MasterSeed) (message : FORS.Message) :
    QueryCostAtMost (crateScheme.overPermutation.sign seed message) permutationCallCost
      SphincsCost.KeyGenerationAndSigning.signCost := by
  have h := SphincsCost.KeyGenerationAndSigning.signFields_cost ⟨seed⟩ message
  have heq : KeyGenerationAndSigning.signFields queryPermutation ⟨seed⟩ message =
      Option.map ofModelSignature <$> crateScheme.overPermutation.sign seed message :=
    (simulateQ_crateSign seed message).symm
  rw [heq] at h
  exact (isQueryBound_map_iff _ _ _ _ _).1 h

theorem crate_verify_cost (publicKey : FORS.PublicKey) (forgery : FORS.Forgery) :
    QueryCostAtMost (crateScheme.overPermutation.verify publicKey forgery) permutationCallCost
      SphincsCost.Verification.verifyCost := by
  have h := SphincsCost.Verification.verifyFields_cost (ofModelPublicKey publicKey) forgery.message
    (ofModelSignature forgery.signature)
  have heq : Verification.verifyFields queryPermutation (ofModelPublicKey publicKey) forgery.message
      (ofModelSignature forgery.signature) =
      crateScheme.overPermutation.verify publicKey forgery := by
    have hv := (simulateQ_verify (ofModelPublicKey publicKey) forgery.message
      (ofModelSignature forgery.signature)).symm
    have hs : toModelSignature (ofModelSignature forgery.signature) = forgery.signature :=
      signatureEquiv.left_inv forgery.signature
    rw [hs] at hv
    exact hv
  rw [heq] at h
  exact h

/-- **The crate's copy over `π` at the adversary's own count**: `StronglyUnforgeable` with the
constant `c + 1`, up to `signatureLimit` signing requests. -/
theorem crateScheme_stronglyUnforgeableAdv {c : ℕ} (h : AdvBound c) :
    StronglyUnforgeable crateScheme.overPermutation signatureLimit (c + 1) 127 :=
  stronglyUnforgeable_of_romBoundAdv crateScheme (by norm_num) (crateScheme_romBoundAdv h _)
    crate_keygen_cost (fun seed message ↦ crate_sign_cost seed message) crate_verify_cost
    SphincsCost.total_le

/-! ## VCVio's scheme, through the maps -/

/-- **leanSPHINCS in VCVio's game at the adversary's own count**, from the model's: VCVio's game
is the crate's copy's against the mapped adversary, which makes the same calls of
`π` and `π⁻¹` and the same signing requests. -/
theorem stronglyUnforgeableAdv_of_model {c : ℕ} (h : AdvBound c) :
    StronglyUnforgeable RandomPermutationModel.sufCmaSchemeVcv signatureLimit (c + 1) 127 := by
  intro q main hq hn
  have hgame := Transport.forgeryGame_eq crateScheme limitedScheme SecretKey.mk
    ofModelPublicKeyBytes SecretKey.mk (Option.map ofModelSignatureBytes) toModelForgery rfl
    (fun seed ↦ (simulateQ_crateKeygen seed).symm)
    (fun seed message ↦ (simulateQ_crateSign_bytes seed message).symm)
    (fun publicKey forgery ↦ (Verification.verify_toPublicKey queryPermutation
      (ofModelPublicKey publicKey) forgery.message forgery.signature).trans
      (simulateQ_verify (ofModelPublicKey publicKey) forgery.message forgery.signature.fields).symm)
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
  rw [forgeryGame_overPermutation, ← hgame] at key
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

**The end theorem.** `Sphincs.leanSphincsStronglyUnforgeable` proves
`Sphincs.LeanSphincsStronglyUnforgeable` (`Statement/LeanSphincs.lean`): an adversary that itself
makes at most `q` calls of `π` and `π⁻¹` and at most `1,182,000,000` signing requests forges with
probability at most `(q + 2^19) / 2^127`; the signer's hashing, its WOTS+C counter search
included, key generation and the forgery's verification are not charged to `q`. The route: the
random-oracle theorem at the adversary's own count, `FORS.Lifetimes.h26_layered_adversary`
(`(q + 265072) / 2^127` for FORS's model `FORS.Scheme.RandomOracle` at the deployed configuration, leanVM
main `40f877dc`: key generation's `264193` hash calls and the verification's `879` are the
constant), moved to the crate's key generation and signer in the model's hash monad (`FORS.Scheme.RandomOracle`,
by `Common.SufCma.StaticSwap.romBoundAdv`), to the random-permutation model by
`Common.SufCma.stronglyUnforgeable_of_romBoundAdv` (the indifferentiability term one unit more),
to VCVio's game of the statement's scheme through the maps
(`Sphincs.Model.stronglyUnforgeableAdv_of_model`, `leanSphincsStronglyUnforgeableVcv`), and to the
statement's game, VCVio's once read in VCVio (`leanSphincsStronglyUnforgeable_iff_vcv`).
-/

namespace Sphincs

/-- The proof's constant fits the statement's. -/
example : 265072 + 1 ≤ securitySlack := by decide

/-- **leanSPHINCS is strongly unforgeable in the random-permutation model, in VCVio**:
`(q + 2^19) · 2^-127` for an adversary making `q` calls of `π` and `π⁻¹` itself, up to
`1,182,000,000` signing requests. -/
theorem leanSphincsStronglyUnforgeableVcv : LeanSphincsStronglyUnforgeableVcv :=
  Model.stronglyUnforgeable_mono_slack
    (Model.stronglyUnforgeableAdv_of_model
      (fun adversary q hq ↦ FORS.Lifetimes.h26_layered_adversary adversary q hq))
    (by decide)

/-- **leanSPHINCS is strongly unforgeable in the random-permutation model**: `(q + 2^19) / 2^127`
for an adversary making `q` calls of `π` and `π⁻¹` itself, up to `1,182,000,000` signing requests.
`leanSphincsStronglyUnforgeableVcv` carried to the statement's model. -/
theorem leanSphincsStronglyUnforgeable : LeanSphincsStronglyUnforgeable :=
  leanSphincsStronglyUnforgeable_iff_vcv.mpr leanSphincsStronglyUnforgeableVcv

end Sphincs
