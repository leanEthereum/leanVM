module

public import Sphincs.Hashes
public import LeanSphincs.Scheme.Spec

/-!
# The statement's scheme is the proof's

Over the model's permutation (`Common.queryPermutation`), each algorithm of the statement's
leanSPHINCS (`Sphincs/Statement/LeanSphincs.lean`) is the same computation as the proof's scheme on bytes
(`leanSphincs.Spec`, `LeanSphincs/Scheme/Spec.lean`): key generation (`keygenBytes_eq`), signing
(`signBytes_eq`) and verification (`verifyBytes_eq`), the signing key read field by field
(`SigningKey.toSpec`). Each step is the proof's step of the same name, its hashes the same sponges
(`Sphincs.Hashes`).
-/

@[expose] public section

namespace Sphincs.SpecEq

open leanSphincs
open HashSig (HashInput)

local notation "qP" => Common.queryPermutation

/-- The signing key as the proof's. -/
def _root_.Sphincs.SigningKey.toSpec (key : SigningKey) : Spec.SecretKey :=
  ⟨key.seed, key.publicSeed, key.prfKey, key.root, keptHeight, key.kept, key.surrogates⟩

/-- The proof's secret key as the statement's signing key. -/
def ofSpec (key : Spec.SecretKey) : SigningKey :=
  ⟨key.S, key.P, key.prf, key.root, key.kept, key.surrogates⟩

theorem ofSpec_toSpec (key : SigningKey) : ofSpec key.toSpec = key := rfl

theorem toSpec_ofSpec (key : Spec.SecretKey) (hb : key.b = keptHeight) :
    (ofSpec key).toSpec = key := by
  cases key
  subst hb
  rfl

/-! ## The hashes and the bytes -/

theorem keccak_qP : keccak qP = Spec.keccak256 :=
  funext fun data ↦ Hashes.keccak_eq _ data

theorem shake_qP : HashSig.OverPermutation.shake256 qP = Spec.shake256 :=
  funext fun data ↦ funext fun length ↦ Hashes.shake_eq _ data length

theorem chunks_valueBytes (x : HashInput) : chunks x valueBytes = Spec.chunks x Spec.N :=
  Hashes.chunks_eq_toChunks _ (by decide) x

theorem chunks_opening (x : HashInput) :
    chunks x ((forsTreeHeight + 1) * valueBytes) = Spec.chunks x ((Spec.A + 1) * Spec.N) :=
  Hashes.chunks_eq_toChunks _ (by decide) x

theorem messageFrame_eq : messageFrame = Spec.FRAME := by decide +kernel

theorem schemeTag_eq : schemeTag = Spec.TAG := by decide +kernel

/-! ## The steps -/

theorem tweakableHash_eq (P address x : HashInput) :
    tweakableHash qP P address x = Spec.th P address x := by
  simp only [tweakableHash, Spec.th, keccak_qP]
  rfl

theorem secrets_eq (P S : HashInput) (count : Nat) (address : HashInput) :
    secrets qP P S count address = Spec.secrets P S count address := by
  simp only [secrets, Spec.secrets, shake_qP, chunks_valueBytes]
  rfl

theorem merkleLevels_eq (node : Nat → Nat → HashInput → Spec.Perm HashInput) :
    ∀ (height : Nat) (leaves : List HashInput),
      merkleLevels node height leaves = Spec.merkle node height leaves
  | 0, _ => rfl
  | height + 1, leaves => by
    simp only [merkleLevels, Spec.merkle, merkleLevels_eq node height leaves]

theorem climb_eq (node : Nat → Nat → HashInput → Spec.Perm HashInput) (value : HashInput)
    (index : Nat) (path : List HashInput) :
    climb node value index path = Spec.climb node value index path := rfl

theorem chain_eq (P : HashInput) (layer tree leaf i : Nat) (value : HashInput) (start stop : Nat) :
    chain qP P layer tree leaf i value start stop =
      Spec.chain P layer tree leaf i value start stop := by
  simp only [chain, Spec.chain, tweakableHash_eq]
  rfl

theorem digits_eq (P : HashInput) (layer tree leaf : Nat) (M counter : HashInput) :
    digits qP P layer tree leaf M counter = Spec.digits P layer tree leaf M counter := by
  simp only [digits, Spec.digits, keccak_qP]
  rfl

theorem wotsSecrets_eq (P S : HashInput) (layer tree leaf : Nat) :
    wotsSecrets qP P S layer tree leaf = Spec.wotsSecrets P S layer tree leaf := by
  simp only [wotsSecrets, Spec.wotsSecrets, secrets_eq]
  rfl

theorem wotsPublicKey_eq (P S : HashInput) (layer tree leaf : Nat) :
    wotsPublicKey qP P S layer tree leaf = Spec.wotsPk P S layer tree leaf := by
  simp only [wotsPublicKey, Spec.wotsPk, wotsSecrets_eq, chain_eq, tweakableHash_eq]
  rfl

theorem wotsCounter_eq (P : HashInput) (layer tree leaf : Nat) (M : HashInput) :
    ∀ (attempts c : Nat),
      wotsCounter qP P layer tree leaf M attempts c = Spec.wotsCounter P layer tree leaf M attempts c
  | 0, _ => rfl
  | attempts + 1, c => by
    simp only [wotsCounter, Spec.wotsCounter, digits_eq, wotsCounter_eq P layer tree leaf M attempts]
    rfl

theorem wotsSign_eq (P S : HashInput) (layer tree leaf : Nat) (M : HashInput) :
    wotsSign qP P S layer tree leaf M = Spec.wotsSign P S layer tree leaf M := by
  simp only [wotsSign, Spec.wotsSign, wotsCounter_eq, wotsSecrets_eq, chain_eq]
  rfl

theorem wotsPublicKeyFromSignature_eq (P : HashInput) (layer tree leaf : Nat) (M sig : HashInput) :
    wotsPublicKeyFromSignature qP P layer tree leaf M sig =
      Spec.wotsPkFromSig P layer tree leaf M sig := by
  simp only [wotsPublicKeyFromSignature, Spec.wotsPkFromSig, digits_eq, chain_eq, tweakableHash_eq,
    chunks_valueBytes]
  rfl

theorem treeNode_eq (P : HashInput) (layer tree : Nat) :
    treeNode qP P layer tree = Spec.treeNode P layer tree := by
  funext z i x
  exact tweakableHash_eq _ _ _

theorem forsNode_eq (P : HashInput) (tree leaf c : Nat) :
    forsNode qP P tree leaf c = Spec.forsNode P tree leaf c := by
  funext z i x
  exact tweakableHash_eq _ _ _

theorem forsSign_eq (P S : HashInput) (tree leaf : Nat) (indices : List Nat) :
    forsSign qP P S tree leaf indices = Spec.forsSign P S tree leaf indices := by
  simp only [forsSign, Spec.forsSign, forsNode_eq, secrets_eq, merkleLevels_eq, tweakableHash_eq]
  rfl

theorem forsPublicKeyFromSignature_eq (P : HashInput) (tree leaf : Nat) (indices : List Nat)
    (sig : HashInput) :
    forsPublicKeyFromSignature qP P tree leaf indices sig =
      Spec.forsPkFromSig P tree leaf indices sig := by
  simp only [forsPublicKeyFromSignature, Spec.forsPkFromSig, forsNode_eq, climb_eq,
    tweakableHash_eq, chunks_valueBytes, chunks_opening]
  rfl

theorem messageDigest_eq (R P root message : HashInput) :
    messageDigest qP R P root message = Spec.digest R P root message := by
  simp only [messageDigest, Spec.digest, messageDigestInput, keccak_qP, messageFrame_eq]
  rfl

theorem position_eq (index layer : Nat) : position index layer = Spec.position index layer := rfl

/-! ## Key generation, signing, verification -/

/-- **Key generation** is the proof's, the signing key read as the proof's. -/
theorem keygenBytes_eq (S : HashInput) :
    (fun keys ↦ (keys.1, keys.2.toSpec)) <$> keygenBytes qP S = Spec.keygen S keptHeight := by
  simp only [keygenBytes, Spec.keygen, shake_qP, schemeTag_eq, treeNode_eq, wotsPublicKey_eq,
    merkleLevels_eq, map_bind, show topHeight = 18 from rfl]
  refine bind_congr fun o ↦ bind_congr fun leaves ↦ bind_congr fun kept ↦ ?_
  simp only [show keptHeight < 18 from by decide, ↓reduceIte, secrets_eq, map_pure]
  rfl

theorem randomizer_eq (key : SigningKey) (message : HashInput) :
    ∀ (attempts R : Nat),
      randomizer qP key message attempts R = Spec.randomizer key.toSpec message attempts R
  | 0, _ => rfl
  | attempts + 1, R => by
    simp only [randomizer, Spec.randomizer, messageDigest_eq,
      randomizer_eq key message attempts]
    rfl

theorem signLayer_eq (key : SigningKey) (index layer : Nat) (M : HashInput) :
    signLayer qP key index layer M = Spec.signLayer key.toSpec index layer M := by
  simp only [signLayer, Spec.signLayer, wotsSign_eq, wotsPublicKey_eq, merkleLevels_eq, treeNode_eq]
  rfl

/-- **Signing** is the proof's, on the signing key read as the proof's. -/
theorem signBytes_eq (key : SigningKey) (message : HashInput) :
    signBytes qP key message = Spec.sign key.toSpec message := by
  simp only [signBytes, Spec.sign, keccak_qP, messageFrame_eq, randomizer_eq, forsSign_eq,
    signLayer_eq]
  rfl

theorem verifyLayer_eq (P : HashInput) (index layer : Nat) (M sig : HashInput) :
    verifyLayer qP P index layer M sig = Spec.verifyLayer P index layer M sig := by
  simp only [verifyLayer, Spec.verifyLayer, wotsPublicKeyFromSignature_eq, climb_eq, treeNode_eq,
    chunks_valueBytes]
  rfl

/-- **Verification** is the proof's. -/
theorem verifyBytes_eq (pk message sig : HashInput) :
    verifyBytes qP pk message sig = Spec.verify pk message sig := by
  simp only [verifyBytes, Spec.verify, messageDigest_eq, forsPublicKeyFromSignature_eq,
    verifyLayer_eq]
  rfl

end Sphincs.SpecEq

end
