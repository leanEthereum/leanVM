module

public import Common.SchemeNaturality
public import Common.SufCmaRpm
public import LeanXmss.Vcv
import Common.WithHash
import Common.TwoHash.Shake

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

section Natural

variable {m n : Type → Type} [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
  (φ : ∀ {α}, m α → n α) (hpure : ∀ {α} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (π : KeccakState → m KeccakState)

include hpure hbind

theorem th_natural (parameter : PublicParameter) (fields : AddressFields) (payload : HashInput) :
    φ (th π parameter fields payload) = th (fun x ↦ φ (π x)) parameter fields payload := by
  simp only [th, hbind, hpure, keccakHash_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] in
theorem deriveKeys_natural (secretKey : SecretKey) :
    φ (deriveKeys π secretKey) = deriveKeys (fun x ↦ φ (π x)) secretKey := by
  simp only [deriveKeys, hbind, hpure, shake256_natural φ hpure hbind]

namespace Verification

theorem chainWalk_natural (parameter : PublicParameter) (key : LeafIndex) (chainIndex : ChainIndex)
    (start steps : Nat) (value : Digest) :
    φ (chainWalk π parameter key chainIndex start steps value) =
      chainWalk (fun x ↦ φ (π x)) parameter key chainIndex start steps value := by
  simp only [chainWalk, walkChain_natural φ hpure hbind, tweakableHash, th_natural φ hpure hbind]

theorem leafHash_natural (parameter : PublicParameter) (key : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    φ (leafHash π parameter key endpoints) = leafHash (fun x ↦ φ (π x)) parameter key endpoints :=
  th_natural φ hpure hbind π _ _ _

theorem messageDigest_natural (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomizer : Randomizer) :
    φ (messageDigest π parameter root key message randomizer) =
      messageDigest (fun x ↦ φ (π x)) parameter root key message randomizer := by
  simp only [messageDigest, hbind, hpure, keccakHash_natural φ hpure hbind]

theorem otsLeaf_natural (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomizer : Randomizer) (values : ChainIndex → Digest) :
    φ (otsLeaf π parameter root key message randomizer values) =
      otsLeaf (fun x ↦ φ (π x)) parameter root key message randomizer values := by
  simp only [otsLeaf, hbind, messageDigest_natural φ hpure hbind]
  refine bind_congr fun digest ↦ ?_
  split
  · simp only [hbind, hpure, sequenceFin_natural φ hpure hbind, recoverChain,
      chainWalk_natural φ hpure hbind, leafHash_natural φ hpure hbind]
  · simp only [hpure]

theorem treeFold_natural (parameter : PublicParameter) (key : LeafIndex)
    (path : Fin logLifetime → Digest) (levels : Nat) (value : Digest) :
    φ (treeFold π parameter key path levels value) =
      treeFold (fun x ↦ φ (π x)) parameter key path levels value := by
  simp only [treeFold, foldPath_natural φ hpure hbind, tweakableHash, th_natural φ hpure hbind]

theorem verify_natural (publicKey : PublicKey) (message : Message) (signature : Signature) :
    φ (verify π publicKey message signature) =
      verify (fun x ↦ φ (π x)) publicKey message signature := by
  simp only [verify, verifyFields, hbind, otsLeaf_natural φ hpure hbind]
  refine bind_congr fun leaf ↦ ?_
  split
  · simp only [hbind, hpure, treeFold_natural φ hpure hbind]
  · simp only [hpure]

end Verification

namespace KeyGenerationAndSigning

open Verification

omit [LawfulMonad m] [LawfulMonad n] in
theorem otsSecrets_natural (parameter : PublicParameter) (key : LeafIndex)
    (secretKey : SecretKey) :
    φ (otsSecrets π parameter key secretKey) =
      otsSecrets (fun x ↦ φ (π x)) parameter key secretKey := by
  simp only [otsSecrets, hbind, hpure, shake256_natural φ hpure hbind]

theorem oneTimePublicKey_natural (parameter : PublicParameter) (key : LeafIndex)
    (secretKey : SecretKey) :
    φ (oneTimePublicKey π parameter key secretKey) =
      oneTimePublicKey (fun x ↦ φ (π x)) parameter key secretKey := by
  simp only [oneTimePublicKey, hbind, otsSecrets_natural φ hpure hbind,
    sequenceFin_natural φ hpure hbind, chainWalk_natural φ hpure hbind]

theorem otsSignFrom_natural (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (secretKey : SecretKey) (message : Message) (randomizerBase : Randomizer) :
    ∀ attempts trial : Nat,
      φ (otsSignFrom π parameter root key secretKey message randomizerBase attempts trial) =
        otsSignFrom (fun x ↦ φ (π x)) parameter root key secretKey message randomizerBase
          attempts trial
  | 0, _ => by simp only [otsSignFrom_zero, hpure]
  | attempts + 1, trial => by
    simp only [otsSignFrom_succ, hbind, messageDigest_natural φ hpure hbind]
    refine bind_congr fun digest ↦ ?_
    split
    · simp only [hbind, hpure, otsSecrets_natural φ hpure hbind, sequenceFin_natural φ hpure hbind,
        chainWalk_natural φ hpure hbind]
    · exact otsSignFrom_natural parameter root key secretKey message randomizerBase attempts _

theorem randomizerBaseOf_natural (prfKey : List UInt8) (parameter : PublicParameter)
    (message : Message) (key : LeafIndex) :
    φ (randomizerBaseOf π prfKey parameter message key) =
      randomizerBaseOf (fun x ↦ φ (π x)) prfKey parameter message key := by
  simp only [randomizerBaseOf, hbind, hpure, keccakHash_natural φ hpure hbind]

theorem otsSign_natural (parameter : PublicParameter) (prfKey : List UInt8) (root : Digest)
    (key : LeafIndex) (secretKey : SecretKey) (message : Message) :
    φ (otsSign π parameter prfKey root key secretKey message) =
      otsSign (fun x ↦ φ (π x)) parameter prfKey root key secretKey message := by
  simp only [otsSign, hbind, randomizerBaseOf_natural φ hpure hbind,
    otsSignFrom_natural φ hpure hbind]

theorem treeNode_natural (parameter : PublicParameter) (secretKey : SecretKey)
    (level index : Nat) :
    φ (treeNode π parameter secretKey level index) =
      treeNode (fun x ↦ φ (π x)) parameter secretKey level index := by
  simp only [treeNode, buildTree_natural φ hbind, hbind, oneTimePublicKey_natural φ hpure hbind,
    leafHash_natural φ hpure hbind, tweakableHash, th_natural φ hpure hbind]

theorem treePath_natural (parameter : PublicParameter) (secretKey : SecretKey)
    (key : LeafIndex) :
    φ (treePath π parameter secretKey key) =
      treePath (fun x ↦ φ (π x)) parameter secretKey key := by
  simp only [treePath, sequenceFin_natural φ hpure hbind, treeNode_natural φ hpure hbind]

theorem keygen_natural (secretKey : SecretKey) :
    φ (keygen π secretKey) = keygen (fun x ↦ φ (π x)) secretKey := by
  simp only [keygen, keygenFields, map_natural φ hpure hbind, hbind, hpure,
    deriveKeys_natural φ hpure hbind, treeNode_natural φ hpure hbind]

theorem sign_natural (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message) :
    φ (sign π secretKey leafIndex message) =
      sign (fun x ↦ φ (π x)) secretKey leafIndex message := by
  simp only [sign, signFields, signWithKeys, map_natural φ hpure hbind, hbind,
    deriveKeys_natural φ hpure hbind, treeNode_natural φ hpure hbind,
    otsSign_natural φ hpure hbind]
  refine congrArg _ (bind_congr fun keys ↦ bind_congr fun root ↦ bind_congr fun ots ↦ ?_)
  split
  · simp only [hbind, hpure, treePath_natural φ hpure hbind]
  · simp only [hpure]

end KeyGenerationAndSigning

end Natural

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

open LeanXmss.RandomPermutationModel in
/-- Reading the concrete direct-query bound in VCVio preserves both the game and its budget. -/
theorem directQuerySecurity_iff_vcv : DirectQuerySecurity ↔ DirectQuerySecurityVcv := by
  refine forall_congr' fun q ↦ ?_
  rw [← Rpm.SufCma.forall_adversaryToOracleComp]
  refine forall_congr' fun a ↦ ?_
  rw [Rpm.SufCma.adversaryPermutationCost_eq (SigningResponse := Option LeanXmss.Signature)]
  simp only [Rpm.SufCma.queryCostAtMost_adversary_iff]
  rw [Rpm.Pr_run_le_iff _ _ (show 0 ≤ directForgeryBound q by unfold directForgeryBound; positivity),
    (Rpm.SufCma.run_forgeryGame_evalDistEq _ _ toProbComp_sampleSecretKey toOracleComp_generateKeys
      toOracleComp_sign toOracleComp_verify sufCmaScheme_winningCondition a).prEvent_eq]

end XmssSecurity

end
