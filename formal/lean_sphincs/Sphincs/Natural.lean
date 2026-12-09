module

public import Common.SchemeNaturality
public import Common.SufCmaRpm
public import Sphincs.Vcv
import Common.TwoHash.Shake

/-!
# leanSPHINCS through a monad morphism, and its game read in VCVio

leanSPHINCS's algorithms are written over a permutation `π` in any monad
(`Statement/LeanSphincs.lean`). A monad morphism `φ` carries each over `π` to the same algorithm
over `φ ∘ π` (`keygen_natural`, `sign_natural`, `verify_natural`), from the shared combinators'
(`Common.SchemeNaturality`). Read in VCVio (`Rpm.toOracleComp`), the statement's scheme over the
model's `π` is therefore VCVio's over VCVio's `π`, its secret key VCVio's uniform one and its
winning condition the same on the transcript read as pairs: what
`Rpm.SufCma.stronglyUnforgeable_iff_vcv` asks (`leanSphincsStronglyUnforgeable_iff_vcv`).
-/

@[expose] public section

namespace Sphincs

open HashSig HashSig.OverPermutation
open LeanVM.Semantics (KeccakState)

section Natural

variable {m n : Type → Type} [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
  (φ : ∀ {α}, m α → n α) (hpure : ∀ {α} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (π : KeccakState → m KeccakState)

include hpure hbind

omit [LawfulMonad m] [LawfulMonad n] in
/-- `Sphincs.walkChain` through `φ`, as `HashSig.OverPermutation.walkChain_natural`. -/
theorem walkChain_natural {top : Nat} (step : Fin top → Digest → m Digest) :
    ∀ (start steps : Nat) (value : Digest),
      φ (Sphincs.walkChain step start steps value) =
        Sphincs.walkChain (fun t v ↦ φ (step t v)) start steps value
  | _, 0, _ => by simp only [Sphincs.walkChain, hpure]
  | start, steps + 1, value => by
    simp only [Sphincs.walkChain, hbind, walkChain_natural step start steps]
    refine bind_congr fun previous ↦ ?_
    split <;> simp only [hpure]

omit [LawfulMonad m] [LawfulMonad n] in
/-- `Sphincs.foldPath` through `φ`, as `HashSig.OverPermutation.foldPath_natural`. -/
theorem foldPath_natural (node : Nat → Nat → HashInput → m Digest) (index : Nat)
    (path : Nat → Digest) :
    ∀ (levels : Nat) (value : Digest),
      φ (Sphincs.foldPath node index path levels value) =
        Sphincs.foldPath (fun l i x ↦ φ (node l i x)) index path levels value
  | 0, _ => by simp only [Sphincs.foldPath, hpure]
  | l + 1, value => by
    simp only [Sphincs.foldPath, hbind, foldPath_natural node index path l]

namespace Verification

theorem addressedHash_natural (publicSeed : PublicParameter) (address : Address)
    (payload : HashInput) :
    φ (addressedHash π publicSeed address payload) =
      addressedHash (fun x ↦ φ (π x)) publicSeed address payload := by
  simp only [addressedHash, hbind, hpure, keccakHash_natural φ hpure hbind]

theorem chainWalk_natural (publicSeed : PublicParameter) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) (chainIndex : ChainIndex) (start steps : Nat) (value : Digest) :
    φ (chainWalk π publicSeed layer tree leaf chainIndex start steps value) =
      chainWalk (fun x ↦ φ (π x)) publicSeed layer tree leaf chainIndex start steps value := by
  simp only [chainWalk, Sphincs.walkChain_natural φ hpure hbind, tweakableHash,
    addressedHash_natural φ hpure hbind]

theorem otsLeaf_natural (publicSeed : PublicParameter) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) (message : Digest) (counter : EncodingCounter)
    (values : ChainIndex → Digest) :
    φ (otsLeaf π publicSeed layer tree leaf message counter values) =
      otsLeaf (fun x ↦ φ (π x)) publicSeed layer tree leaf message counter values := by
  simp only [otsLeaf, encode, tweakableHash, hbind, addressedHash_natural φ hpure hbind,
    bind_assoc, pure_bind]
  refine bind_congr fun digest ↦ ?_
  split
  · simp only [hbind, hpure, sequenceFin_natural φ hpure hbind, recoverChain, leafHash,
      chainWalk_natural φ hpure hbind, tweakableHash, addressedHash_natural φ hpure hbind]
  · simp only [hpure]

theorem treeFold_natural (publicSeed : PublicParameter) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) (path : Nat → Digest) (levels : Nat) (value : Digest) :
    φ (treeFold π publicSeed layer tree leaf path levels value) =
      treeFold (fun x ↦ φ (π x)) publicSeed layer tree leaf path levels value := by
  simp only [treeFold, Sphincs.foldPath_natural φ hpure hbind, tweakableHash,
    addressedHash_natural φ hpure hbind]

theorem forsPublicKey_natural (publicSeed : PublicParameter) (index : Index)
    (roots : ForsTreeIndex → Digest) :
    φ (forsPublicKey π publicSeed index roots) =
      forsPublicKey (fun x ↦ φ (π x)) publicSeed index roots :=
  addressedHash_natural φ hpure hbind π _ _ _

theorem forsRecover_natural (publicSeed : PublicParameter) (index : Index)
    (leaves : ForsTreeIndex → ForsLeafIndex) (opening : ForsTreeIndex → ForsTreeOpening) :
    φ (forsRecover π publicSeed index leaves opening) =
      forsRecover (fun x ↦ φ (π x)) publicSeed index leaves opening := by
  simp only [forsRecover, forsTreeRecover, forsLeafHash, hbind, sequenceFin_natural φ hpure hbind,
    Sphincs.foldPath_natural φ hpure hbind, tweakableHash, addressedHash_natural φ hpure hbind,
    forsPublicKey_natural φ hpure hbind]

theorem messageDigest_natural (publicKey : PublicKeyFields) (randomizer : Randomizer)
    (message : Message) :
    φ (messageDigest π publicKey randomizer message) =
      messageDigest (fun x ↦ φ (π x)) publicKey randomizer message := by
  simp only [messageDigest, messageDigestCall, hbind, hpure, sequenceFin_natural φ hpure hbind,
    keccakHash_natural φ hpure hbind]

theorem verifyLayers_natural (publicSeed : PublicParameter) (index : Index)
    (signature : SignatureFields) :
    ∀ (layersLeft : Nat) (message : Digest),
      φ (verifyLayers π publicSeed index signature layersLeft message) =
        verifyLayers (fun x ↦ φ (π x)) publicSeed index signature layersLeft message
  | 0, _ => by simp only [verifyLayers, hpure]
  | layersLeft + 1, message => by
    simp only [verifyLayers]
    split
    · simp only [hbind, otsLeaf_natural φ hpure hbind]
      refine bind_congr fun value ↦ ?_
      split
      · simp only [hbind, treeFold_natural φ hpure hbind]
        refine bind_congr fun root ↦ ?_
        split
        · simp only [hpure]
        · exact verifyLayers_natural publicSeed index signature layersLeft root
      · simp only [hpure]
    · simp only [hpure]

theorem verify_natural (publicKey : PublicKey) (message : Message) (signature : Signature) :
    φ (verify π publicKey message signature) =
      verify (fun x ↦ φ (π x)) publicKey message signature := by
  simp only [verify, verifyFields, hbind, messageDigest_natural φ hpure hbind,
    forsRecover_natural φ hpure hbind, verifyLayers_natural φ hpure hbind]
  refine bind_congr fun digest ↦ bind_congr fun forsKey ↦ bind_congr fun root ↦ ?_
  split <;> simp only [hpure]

end Verification

namespace KeyGenerationAndSigning

open Verification

theorem expandKey_natural (secretSeed : SecretKey) :
    φ (expandKey π secretSeed) = expandKey (fun x ↦ φ (π x)) secretSeed := by
  simp only [expandKey, hbind, hpure, HashSig.OverPermutation.shake256_natural φ hpure hbind]

theorem secrets_natural (key : ExpandedKey) (domain : KeygenDomain) (count : Nat) :
    φ (secrets π key domain count) = secrets (fun x ↦ φ (π x)) key domain count := by
  simp only [secrets, map_natural φ hpure hbind, HashSig.OverPermutation.shake256_natural φ hpure hbind]

theorem merkleLevelsFrom_natural (node : Nat → Nat → HashInput → m Digest) :
    ∀ (height : Nat) (below : List Digest) (remaining : Nat),
      φ (merkleLevelsFrom node height below remaining) =
        merkleLevelsFrom (fun h i x ↦ φ (node h i x)) height below remaining
  | _, _, 0 => by simp only [merkleLevelsFrom, hpure]
  | height, below, remaining + 1 => by
    simp only [merkleLevelsFrom, hbind, hpure, mapM_natural φ hpure hbind,
      merkleLevelsFrom_natural node (height + 1)]

theorem otsSecrets_natural (key : ExpandedKey) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) :
    φ (otsSecrets π key layer tree leaf) = otsSecrets (fun x ↦ φ (π x)) key layer tree leaf := by
  simp only [otsSecrets, secrets_natural φ hpure hbind]

theorem otsPublicLeaf_natural (key : ExpandedKey) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) :
    φ (otsPublicLeaf π key layer tree leaf) =
      otsPublicLeaf (fun x ↦ φ (π x)) key layer tree leaf := by
  simp only [otsPublicLeaf, hbind, otsSecrets_natural φ hpure hbind,
    sequenceFin_natural φ hpure hbind, chainWalk_natural φ hpure hbind, leafHash, tweakableHash,
    addressedHash_natural φ hpure hbind]

theorem otsSignFrom_natural (key : ExpandedKey) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) (message : Digest) :
    ∀ attempts counter : Nat,
      φ (otsSignFrom π key layer tree leaf message attempts counter) =
        otsSignFrom (fun x ↦ φ (π x)) key layer tree leaf message attempts counter
  | 0, _ => by simp only [otsSignFrom, hpure]
  | attempts + 1, counter => by
    simp only [otsSignFrom, encode, tweakableHash, hbind, bind_assoc, pure_bind,
      addressedHash_natural φ hpure hbind]
    refine bind_congr fun digest ↦ ?_
    split
    · simp only [hbind, hpure, otsSecrets_natural φ hpure hbind, sequenceFin_natural φ hpure hbind,
        chainWalk_natural φ hpure hbind]
    · exact otsSignFrom_natural key layer tree leaf message attempts _

theorem treeLevels_natural (key : ExpandedKey) (layer : Layer) (tree : TreeIndex) :
    φ (treeLevels π key layer tree) = treeLevels (fun x ↦ φ (π x)) key layer tree := by
  simp only [treeLevels, merkleLevels, hbind, mapM_natural φ hpure hbind,
    otsPublicLeaf_natural φ hpure hbind, merkleLevelsFrom_natural φ hpure hbind, tweakableHash,
    addressedHash_natural φ hpure hbind]

theorem forsOpen_natural (key : ExpandedKey) (index : Index)
    (leaves : ForsTreeIndex → ForsLeafIndex) :
    φ (forsOpen π key index leaves) = forsOpen (fun x ↦ φ (π x)) key index leaves := by
  simp only [forsOpen, forsTreeOpen, forsSecrets, forsLeafHash, merkleLevels, hbind, hpure,
    sequenceFin_natural φ hpure hbind, mapM_natural φ hpure hbind, secrets_natural φ hpure hbind,
    merkleLevelsFrom_natural φ hpure hbind, tweakableHash, addressedHash_natural φ hpure hbind,
    forsPublicKey_natural φ hpure hbind]

theorem keygenInternal_natural (key : ExpandedKey) :
    φ (keygenInternal π key) = keygenInternal (fun x ↦ φ (π x)) key := by
  simp only [keygenInternal, hbind, hpure, treeLevels_natural φ hpure hbind]

theorem keygen_natural (secretSeed : SecretKey) :
    φ (keygen π secretSeed) = keygen (fun x ↦ φ (π x)) secretSeed := by
  simp only [keygen, hbind, expandKey_natural φ hpure hbind,
    keygenInternal_natural φ hpure hbind]
  refine bind_congr fun key ↦ bind_congr fun keys ↦ ?_
  obtain ⟨publicKey, top⟩ := keys
  simp only [hpure]

theorem signLayer_natural (key : ExpandedKey) (top : List (List Digest)) (index : Index)
    (layer : Layer) (message : Digest) :
    φ (signLayer π key top index layer message) =
      signLayer (fun x ↦ φ (π x)) key top index layer message := by
  simp only [signLayer, hbind, otsSignFrom_natural φ hpure hbind, otsSign]
  refine bind_congr fun signature ↦ ?_
  split
  · split
    · simp only [hbind, hpure]
    · simp only [hbind, hpure, treeLevels_natural φ hpure hbind]
  · simp only [hpure]

theorem sign_natural (secretKey : SecretKey) (message : Message) :
    φ (sign π secretKey message) = sign (fun x ↦ φ (π x)) secretKey message := by
  simp only [sign, signFields, signWithExpandedKey, map_natural φ hpure hbind, hbind,
    expandKey_natural φ hpure hbind, keygenInternal_natural φ hpure hbind]
  refine congrArg _ (bind_congr fun key ↦ bind_congr fun keys ↦ ?_)
  obtain ⟨publicKey, top⟩ := keys
  simp only [hbind, prfMessage, hpure, bind_assoc, pure_bind, keccakHash_natural φ hpure hbind,
    messageDigest_natural φ hpure hbind, forsOpen_natural φ hpure hbind]
  refine bind_congr fun output ↦ bind_congr fun digest ↦ bind_congr fun fors ↦ ?_
  obtain ⟨forsKey, forsOpening⟩ := fors
  simp only [signLayer_natural φ hpure hbind]
  refine bind_congr fun bottom ↦ ?_
  split
  · simp only [hbind, signLayer_natural φ hpure hbind]
    refine bind_congr fun middle ↦ ?_
    split
    · simp only [hbind, signLayer_natural φ hpure hbind]
      refine bind_congr fun top ↦ ?_
      split <;> simp only [hpure]
    · simp only [hpure]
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

theorem toOracleComp_sign (secretKey : SecretKey) (message : Message) :
    toOracleComp (sufCmaScheme.sign secretKey message) =
      sufCmaSchemeVcv.sign secretKey message := by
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
    (log : OracleSpec.QueryLog (Message →ₒ Option Signature)) (forgery : Forgery) :
    sufCmaScheme.winningCondition (log.map SufCma.logEntry) forgery =
      sufCmaSchemeVcv.winningCondition log forgery := by
  have h : SufCma.SignerReturnedForgery id (log.map SufCma.logEntry) forgery.message
      forgery.signature ↔
        Common.SufCma.SignerReturnedForgery id log forgery.message forgery.signature := by
    simp [SufCma.SignerReturnedForgery, Common.SufCma.SignerReturnedForgery, SufCma.logEntry]
  simp only [sufCmaScheme, sufCmaSchemeVcv]
  exact decide_eq_decide.mpr (not_congr h)

end RandomPermutationModel

open RandomPermutationModel in
/-- **The statement's leanSPHINCS security is VCVio's** (`LeanSphincsStronglyUnforgeableVcv`), the
same statement in the two models. -/
theorem leanSphincsStronglyUnforgeable_iff_vcv :
    LeanSphincsStronglyUnforgeable ↔ LeanSphincsStronglyUnforgeableVcv :=
  Rpm.SufCma.stronglyUnforgeable_iff_vcv _ _ toProbComp_sampleSecretKey toOracleComp_generateKeys
    toOracleComp_sign toOracleComp_verify sufCmaScheme_winningCondition _ _ _

end Sphincs

end
