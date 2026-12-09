module

public import Statement.LeanXmss
import Common.SchemeNaturality

/-!
# leanXMSS over a monad morphism

A map preserving return and bind commutes with key generation, signing and verification. In
particular a signer that queries a fixed permutation computes the same signature as the
deterministic signer using that permutation.
-/

public section

namespace LeanXmss

open HashSig (HashInput HashOutput Message)
open HashSig.OverPermutation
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

theorem schemeSeedOf_natural (secretKey : SecretKey) :
    φ (schemeSeedOf π secretKey) = schemeSeedOf (fun x ↦ φ (π x)) secretKey :=
  keccakHash_natural φ hpure hbind π _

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

theorem messageDigest_natural (parameter : PublicParameter) (key : LeafIndex) (message : Message)
    (randomizer : Randomizer) :
    φ (messageDigest π parameter key message randomizer) =
      messageDigest (fun x ↦ φ (π x)) parameter key message randomizer :=
  th_natural φ hpure hbind π _ _ _

theorem otsLeaf_natural (parameter : PublicParameter) (key : LeafIndex) (message : Message)
    (randomizer : Randomizer) (values : ChainIndex → Digest) :
    φ (otsLeaf π parameter key message randomizer values) =
      otsLeaf (fun x ↦ φ (π x)) parameter key message randomizer values := by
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
  simp only [treeFold, foldPathWith_natural φ hpure hbind, tweakableHash, th_natural φ hpure hbind]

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

theorem otsSecrets_natural (parameter : PublicParameter) (key : LeafIndex) (seed : HashOutput) :
    φ (otsSecrets π parameter key seed) = otsSecrets (fun x ↦ φ (π x)) parameter key seed := by
  simp only [otsSecrets, sequenceFin_natural φ hpure hbind,
    th_natural φ hpure hbind]

theorem oneTimePublicKey_natural (parameter : PublicParameter) (key : LeafIndex)
    (seed : HashOutput) :
    φ (oneTimePublicKey π parameter key seed) =
      oneTimePublicKey (fun x ↦ φ (π x)) parameter key seed := by
  simp only [oneTimePublicKey, hbind, otsSecrets_natural φ hpure hbind,
    sequenceFin_natural φ hpure hbind, chainWalk_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] in
theorem searchRandomizers_natural (check : Randomizer → m (Option Encoding)) (base : Randomizer) :
    ∀ attempts t : Nat, φ (searchRandomizers check base attempts t) =
      searchRandomizers (fun r ↦ φ (check r)) base attempts t
  | 0, _ => by simp only [searchRandomizers, hpure]
  | n+1, t => by
    simp only [searchRandomizers, hbind]
    apply bind_congr
    intro v
    cases v <;> simp only [hpure, searchRandomizers_natural check base n (t+1)]

theorem otsSignFrom_natural (parameter : PublicParameter) (key : LeafIndex) (seed : HashOutput)
    (message : Message) (base : Randomizer) (attempts t : Nat) :
    φ (otsSignFrom π parameter key seed message base attempts t) =
      otsSignFrom (fun x ↦ φ (π x)) parameter key seed message base attempts t := by
  simp only [otsSignFrom, hbind, searchRandomizers_natural φ hpure hbind,
    map_natural φ hpure hbind, messageDigest_natural φ hpure hbind]
  apply bind_congr
  intro v
  rcases v with _ | ⟨r, digits⟩
  · exact hpure _
  · simp only [hbind, hpure, otsSecrets_natural φ hpure hbind,
      sequenceFin_natural φ hpure hbind, chainWalk_natural φ hpure hbind]

theorem otsSign_natural (parameter : PublicParameter) (key : LeafIndex) (seed : HashOutput)
    (message : Message) :
    φ (otsSign π parameter key seed message) =
      otsSign (fun x ↦ φ (π x)) parameter key seed message := by
  simp only [otsSign, hbind, th_natural φ hpure hbind, otsSignFrom_natural φ hpure hbind]

theorem treeNode_natural (parameter : PublicParameter) (seed : HashOutput) (level index : Nat) :
    φ (treeNode π parameter seed level index) =
      treeNode (fun x ↦ φ (π x)) parameter seed level index := by
  simp only [treeNode, buildTreeWith_natural φ hbind, hbind, oneTimePublicKey_natural φ hpure hbind,
    leafHash_natural φ hpure hbind, tweakableHash, th_natural φ hpure hbind]

theorem treePath_natural (parameter : PublicParameter) (seed : HashOutput) (key : LeafIndex) :
    φ (treePath π parameter seed key) = treePath (fun x ↦ φ (π x)) parameter seed key := by
  simp only [treePath, sequenceFin_natural φ hpure hbind, treeNode_natural φ hpure hbind]

theorem publicParameterOf_natural (seed : HashOutput) :
    φ (publicParameterOf π seed) = publicParameterOf (fun x ↦ φ (π x)) seed :=
  th_natural φ hpure hbind π _ _ _

theorem keygen_natural (secretKey : SecretKey) :
    φ (keygen π secretKey) = keygen (fun x ↦ φ (π x)) secretKey := by
  simp only [keygen, keygenFields, map_natural φ hpure hbind, hbind, hpure,
    schemeSeedOf_natural φ hpure hbind, publicParameterOf_natural φ hpure hbind,
    treeNode_natural φ hpure hbind]

theorem sign_natural (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message) :
    φ (sign π secretKey leafIndex message) =
      sign (fun x ↦ φ (π x)) secretKey leafIndex message := by
  simp only [sign, signFields, signWithSchemeSeed, map_natural φ hpure hbind, hbind,
    schemeSeedOf_natural φ hpure hbind, publicParameterOf_natural φ hpure hbind,
    otsSign_natural φ hpure hbind]
  refine congrArg _ (bind_congr fun seed ↦ bind_congr fun parameter ↦ bind_congr fun ots ↦ ?_)
  split
  · simp only [hbind, hpure, treePath_natural φ hpure hbind]
  · simp only [hpure]

end KeyGenerationAndSigning

end Natural

end LeanXmss
