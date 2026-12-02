module

public import Common.SchemeNaturality
public import Common.SufCmaRpm

/-!
# leanXMSS through a monad morphism, and its game read in VCVio

leanXMSS's algorithms are written over a permutation `π` in any monad (`Statement/LeanXmss.lean`).
A monad morphism `φ` carries each over `π` to the same algorithm over `φ ∘ π`
(`keygenFromSeed_natural`, `sign_natural`, `verify_natural`), from the shared combinators'
(`Common.SchemeNaturality`). Read in VCVio (`Rpm.toOracleComp`), the statement's scheme over the
model's `π` is therefore VCVio's over VCVio's `π`, and its winning condition the same on the
transcript read as pairs (`sufCmaScheme_winningCondition`): what
`Rpm.SufCma.stronglyUnforgeable_of_vcv` asks.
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

theorem th_natural (parameter : PublicParameter) (fields : TweakFields) (payload : HashInput) :
    φ (th π parameter fields payload) = th (fun x ↦ φ (π x)) parameter fields payload := by
  simp only [th, hbind, hpure, keccakHash_natural φ hpure hbind]

theorem thPair_natural (parameter : PublicParameter) (fields : TweakFields) (payload : HashInput) :
    φ (thPair π parameter fields payload) = thPair (fun x ↦ φ (π x)) parameter fields payload :=
  keccakHash_natural φ hpure hbind π _

theorem schemeSeedOf_natural (seed : MasterSeed) :
    φ (schemeSeedOf π seed) = schemeSeedOf (fun x ↦ φ (π x)) seed :=
  keccakHash_natural φ hpure hbind π _

namespace Verification

theorem chainWalk_natural (parameter : PublicParameter) (layer : Layer) (key : KeyIndex)
    (chainIndex : ChainIndex) (start steps : Nat) (value : Digest) :
    φ (chainWalk π parameter layer key chainIndex start steps value) =
      chainWalk (fun x ↦ φ (π x)) parameter layer key chainIndex start steps value := by
  simp only [chainWalk, walkChain_natural φ hpure hbind, tweakableHash, th_natural φ hpure hbind]

theorem leafHash_natural (parameter : PublicParameter) (layer : Layer) (key : KeyIndex)
    (endpoints : ChainIndex → Digest) :
    φ (leafHash π parameter layer key endpoints) =
      leafHash (fun x ↦ φ (π x)) parameter layer key endpoints :=
  th_natural φ hpure hbind π _ _ _

theorem messageDigest_natural (parameter : PublicParameter) (layer : Layer) (key : KeyIndex)
    (message : HashInput) (randomizer : Randomizer) :
    φ (messageDigest π parameter layer key message randomizer) =
      messageDigest (fun x ↦ φ (π x)) parameter layer key message randomizer :=
  th_natural φ hpure hbind π _ _ _

theorem otsLeaf_natural (parameter : PublicParameter) (layer : Layer) (key : KeyIndex)
    (message : HashInput) (randomizer : Randomizer) (values : ChainIndex → Digest) :
    φ (otsLeaf π parameter layer key message randomizer values) =
      otsLeaf (fun x ↦ φ (π x)) parameter layer key message randomizer values := by
  simp only [otsLeaf, hbind, messageDigest_natural φ hpure hbind]
  refine bind_congr fun digest ↦ ?_
  split
  · simp only [hbind, hpure, sequenceFin_natural φ hpure hbind, recoverChain,
      chainWalk_natural φ hpure hbind, leafHash_natural φ hpure hbind]
  · simp only [hpure]

theorem treeFold_natural (parameter : PublicParameter) (layer : Layer) (key : KeyIndex)
    (path : Fin layerHeight → Digest) (levels : Nat) (value : Digest) :
    φ (treeFold π parameter layer key path levels value) =
      treeFold (fun x ↦ φ (π x)) parameter layer key path levels value := by
  simp only [treeFold, foldPath_natural φ hpure hbind, tweakableHash, th_natural φ hpure hbind]

theorem layerRoot_natural (parameter : PublicParameter) (layer : Layer) (key : KeyIndex)
    (message : HashInput) (layerSignature : LayerSignature) :
    φ (layerRoot π parameter layer key message layerSignature) =
      layerRoot (fun x ↦ φ (π x)) parameter layer key message layerSignature := by
  simp only [layerRoot, hbind, otsLeaf_natural φ hpure hbind]
  refine bind_congr fun leaf ↦ ?_
  split
  · simp only [hbind, hpure, treeFold_natural φ hpure hbind]
  · simp only [hpure]

theorem verify_natural (publicKey : PublicKey) (message : Message) (signature : Signature) :
    φ (verify π publicKey message signature) =
      verify (fun x ↦ φ (π x)) publicKey message signature := by
  simp only [verify, hbind, layerRoot_natural φ hpure hbind]
  refine bind_congr fun bottomRoot ↦ ?_
  split
  · simp only [hbind, layerRoot_natural φ hpure hbind]
    refine bind_congr fun root ↦ ?_
    split <;> simp only [hpure]
  · simp only [hpure]

end Verification

namespace KeyGenerationAndSigning

open Verification

theorem otsSecrets_natural (parameter : PublicParameter) (layer : Layer) (key : KeyIndex)
    (seed : MasterSeed) :
    φ (otsSecrets π parameter layer key seed) =
      otsSecrets (fun x ↦ φ (π x)) parameter layer key seed := by
  simp only [otsSecrets, hbind, hpure, sequenceFin_natural φ hpure hbind,
    thPair_natural φ hpure hbind]

theorem oneTimePublicKey_natural (parameter : PublicParameter) (layer : Layer) (key : KeyIndex)
    (seed : MasterSeed) :
    φ (oneTimePublicKey π parameter layer key seed) =
      oneTimePublicKey (fun x ↦ φ (π x)) parameter layer key seed := by
  simp only [oneTimePublicKey, hbind, otsSecrets_natural φ hpure hbind,
    sequenceFin_natural φ hpure hbind, chainWalk_natural φ hpure hbind]

theorem otsSignFrom_natural (parameter : PublicParameter) (layer : Layer) (key : KeyIndex)
    (seed : MasterSeed) (message : HashInput) (randomizerBase : Randomizer) :
    ∀ attempts trial : Nat,
      φ (otsSignFrom π parameter layer key seed message randomizerBase attempts trial) =
        otsSignFrom (fun x ↦ φ (π x)) parameter layer key seed message randomizerBase attempts trial
  | 0, _ => by simp only [otsSignFrom, hpure]
  | attempts + 1, trial => by
    simp only [otsSignFrom, hbind, messageDigest_natural φ hpure hbind]
    refine bind_congr fun digest ↦ ?_
    split
    · simp only [hbind, hpure, otsSecrets_natural φ hpure hbind, sequenceFin_natural φ hpure hbind,
        chainWalk_natural φ hpure hbind]
    · exact otsSignFrom_natural parameter layer key seed message randomizerBase attempts _

theorem otsSign_natural (parameter : PublicParameter) (layer : Layer) (key : KeyIndex)
    (seed : MasterSeed) (message : HashInput) :
    φ (otsSign π parameter layer key seed message) =
      otsSign (fun x ↦ φ (π x)) parameter layer key seed message := by
  simp only [otsSign, hbind, th_natural φ hpure hbind, otsSignFrom_natural φ hpure hbind]

theorem treeNode_natural (parameter : PublicParameter) (layer : Layer) (seed : MasterSeed)
    (level index : Nat) :
    φ (treeNode π parameter layer seed level index) =
      treeNode (fun x ↦ φ (π x)) parameter layer seed level index := by
  simp only [treeNode, buildTree_natural φ hbind, hbind, oneTimePublicKey_natural φ hpure hbind,
    leafHash_natural φ hpure hbind, tweakableHash, th_natural φ hpure hbind]

theorem treePath_natural (parameter : PublicParameter) (layer : Layer) (seed : MasterSeed)
    (key : KeyIndex) :
    φ (treePath π parameter layer seed key) = treePath (fun x ↦ φ (π x)) parameter layer seed key := by
  simp only [treePath, sequenceFin_natural φ hpure hbind, treeNode_natural φ hpure hbind]

theorem keygenFromSeed_natural (masterSeed : MasterSeed) :
    φ (keygenFromSeed π masterSeed) = keygenFromSeed (fun x ↦ φ (π x)) masterSeed := by
  have hparameter : ∀ seed, φ (publicParameterOf π seed) =
      publicParameterOf (fun x ↦ φ (π x)) seed := fun _ ↦ th_natural φ hpure hbind π _ _ _
  simp only [keygenFromSeed, hbind, hpure, schemeSeedOf_natural φ hpure hbind, hparameter,
    treeNode_natural φ hpure hbind]

theorem signLayer_natural (seed : MasterSeed) (parameter : PublicParameter) (layer : Layer)
    (key : KeyIndex) (message : HashInput) :
    φ (signLayer π seed parameter layer key message) =
      signLayer (fun x ↦ φ (π x)) seed parameter layer key message := by
  simp only [signLayer, hbind, otsSign_natural φ hpure hbind]
  refine bind_congr fun signature ↦ ?_
  split
  · simp only [hbind, hpure, treePath_natural φ hpure hbind]
  · simp only [hpure]

theorem sign_natural (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message) :
    φ (sign π secretKey leafIndex message) = sign (fun x ↦ φ (π x)) secretKey leafIndex message := by
  simp only [sign, signWithSchemeSeed, hbind, schemeSeedOf_natural φ hpure hbind,
    signLayer_natural φ hpure hbind]
  refine bind_congr fun seed ↦ bind_congr fun bottom ↦ ?_
  split
  · simp only [hbind, treeNode_natural φ hpure hbind, signLayer_natural φ hpure hbind]
    refine bind_congr fun bottomRoot ↦ bind_congr fun top ↦ ?_
    split <;> simp only [hpure]
  · simp only [hpure]

end KeyGenerationAndSigning

end Natural

/-! ## The statement's scheme read in VCVio -/

namespace RandomPermutationModel

open Rpm

theorem toOracleComp_keygenFromSeed (seed : MasterSeed) :
    toOracleComp (sufCmaScheme.generateKeys seed) = sufCmaSchemeVcv.generateKeys seed := by
  simp only [sufCmaScheme, sufCmaSchemeVcv]
  rw [KeyGenerationAndSigning.keygenFromSeed_natural (fun x ↦ toOracleComp x) toOracleComp_pure
    toOracleComp_bind]
  simp only [toOracleComp_queryPermutation]

theorem toOracleComp_sign (secretKey : SecretKey) (request : SigningRequest) :
    toOracleComp (sufCmaScheme.sign secretKey request) = sufCmaSchemeVcv.sign secretKey request := by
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
    simp [SigningTranscript.NoLeafIndexReused, SigningTranscript.NoLeafIndexReusedVcv, List.map_map,
      Function.comp_def, SufCma.logEntry]
  simp only [sufCmaScheme, sufCmaSchemeVcv]
  exact decide_eq_decide.mpr (and_congr hreused (not_congr h))

end RandomPermutationModel

end LeanXmss
