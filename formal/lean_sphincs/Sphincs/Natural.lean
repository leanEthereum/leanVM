module

public import Common.SchemeNaturality
public import Common.SufCmaRpm
public import Sphincs.Vcv
import Common.TwoHash.Shake

/-!
# leanSPHINCS through a monad morphism, and its game read in VCVio

leanSPHINCS's algorithms are written over a permutation `π` in any monad
(`Statement/LeanSphincs.lean`). A monad morphism `φ` carries each over `π` to the same algorithm
over `φ ∘ π` (`keygen_natural`, `sign_natural`, `verify_natural`). Read in VCVio
(`Rpm.toOracleComp`), the statement's scheme over the model's `π` is therefore VCVio's over VCVio's
`π`, its secret key VCVio's uniform one and its winning condition the same on the transcript read as
pairs: what `Rpm.SufCma.stronglyUnforgeable_iff_vcv` asks
(`leanSphincsStronglyUnforgeable_iff_vcv`).
-/

@[expose] public section

namespace Sphincs

open HashSig (Message)
open HashSig.OverPermutation (map_natural mapM_natural shake256_natural)
open LeanVM.Semantics (KeccakState)

section Natural

variable {m n : Type → Type} [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
  (φ : ∀ {α}, m α → n α) (hpure : ∀ {α} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (π : KeccakState → m KeccakState)

include hpure hbind

omit [LawfulMonad m] [LawfulMonad n] in
theorem foldlM_natural {α β : Type} (f : β → α → m β) :
    ∀ (l : List α) (init : β), φ (l.foldlM f init) = l.foldlM (fun b a ↦ φ (f b a)) init
  | [], _ => by simp only [List.foldlM_nil, hpure]
  | a :: l, init => by
    simp only [List.foldlM_cons, hbind, foldlM_natural f l]

theorem keccak_natural (data : Bytes) : φ (keccak π data) = keccak (fun x ↦ φ (π x)) data := by
  rw [keccak, map_natural φ hpure hbind,
    LeanVM.Protocol.KeccakHash.keccak256With_natural φ hpure hbind, keccak]

theorem tweakableHash_natural (P address x : Bytes) :
    φ (tweakableHash π P address x) = tweakableHash (fun x ↦ φ (π x)) P address x := by
  rw [tweakableHash, map_natural φ hpure hbind, keccak_natural φ hpure hbind, tweakableHash]

theorem secrets_natural (P S : Bytes) (count : Nat) (address : Bytes) :
    φ (secrets π P S count address) = secrets (fun x ↦ φ (π x)) P S count address := by
  rw [secrets, map_natural φ hpure hbind, shake, shake256_natural φ hpure hbind, secrets, shake]

theorem merkleLevels_natural (node : Nat → Nat → Bytes → m Bytes) :
    ∀ (height : Nat) (leaves : List Bytes),
      φ (merkleLevels node height leaves) =
        merkleLevels (fun z i x ↦ φ (node z i x)) height leaves
  | 0, _ => hpure _
  | height + 1, leaves => by
    simp only [merkleLevels, hbind, hpure, mapM_natural φ hpure hbind,
      merkleLevels_natural node height leaves]

theorem climb_natural (node : Nat → Nat → Bytes → m Bytes) (value : Bytes) (index : Nat)
    (path : List Bytes) :
    φ (climb node value index path) = climb (fun z i x ↦ φ (node z i x)) value index path := by
  rw [climb, foldlM_natural φ hpure hbind, climb]

theorem chain_natural (P : Bytes) (layer tree leaf i : Nat) (value : Bytes) (start stop : Nat) :
    φ (chain π P layer tree leaf i value start stop) =
      chain (fun x ↦ φ (π x)) P layer tree leaf i value start stop := by
  simp only [chain, foldlM_natural φ hpure hbind, tweakableHash_natural φ hpure hbind]

theorem digits_natural (P : Bytes) (layer tree leaf : Nat) (M counter : Bytes) :
    φ (digits π P layer tree leaf M counter) =
      digits (fun x ↦ φ (π x)) P layer tree leaf M counter := by
  simp only [digits, hbind, hpure, map_natural φ hpure hbind, keccak_natural φ hpure hbind]

theorem wotsPublicKey_natural (P S : Bytes) (layer tree leaf : Nat) :
    φ (wotsPublicKey π P S layer tree leaf) =
      wotsPublicKey (fun x ↦ φ (π x)) P S layer tree leaf := by
  simp only [wotsPublicKey, wotsSecrets, hbind, secrets_natural φ hpure hbind,
    mapM_natural φ hpure hbind, chain_natural φ hpure hbind, tweakableHash_natural φ hpure hbind]

theorem wotsCounter_natural (P : Bytes) (layer tree leaf : Nat) (M : Bytes) :
    ∀ (attempts c : Nat),
      φ (wotsCounter π P layer tree leaf M attempts c) =
        wotsCounter (fun x ↦ φ (π x)) P layer tree leaf M attempts c
  | 0, _ => hpure _
  | attempts + 1, c => by
    simp only [wotsCounter, hbind, digits_natural φ hpure hbind]
    refine bind_congr fun x ↦ ?_
    split
    · exact hpure _
    · exact wotsCounter_natural P layer tree leaf M attempts (c + 1)

theorem wotsSign_natural (P S : Bytes) (layer tree leaf : Nat) (M : Bytes) :
    φ (wotsSign π P S layer tree leaf M) = wotsSign (fun x ↦ φ (π x)) P S layer tree leaf M := by
  simp only [wotsSign, hbind, wotsCounter_natural φ hpure hbind]
  refine bind_congr fun r ↦ ?_
  rcases r with _ | ⟨c, x⟩
  · exact hpure _
  · simp only [wotsSecrets, hbind, hpure, secrets_natural φ hpure hbind,
      mapM_natural φ hpure hbind, chain_natural φ hpure hbind]

theorem wotsPublicKeyFromSignature_natural (P : Bytes) (layer tree leaf : Nat) (M sig : Bytes) :
    φ (wotsPublicKeyFromSignature π P layer tree leaf M sig) =
      wotsPublicKeyFromSignature (fun x ↦ φ (π x)) P layer tree leaf M sig := by
  simp only [wotsPublicKeyFromSignature, hbind, digits_natural φ hpure hbind]
  refine bind_congr fun x ↦ ?_
  split
  · exact hpure _
  · simp only [hbind, mapM_natural φ hpure hbind, chain_natural φ hpure hbind,
      map_natural φ hpure hbind, tweakableHash_natural φ hpure hbind]

theorem treeNode_natural (P : Bytes) (layer tree z i : Nat) (x : Bytes) :
    φ (treeNode π P layer tree z i x) = treeNode (fun x ↦ φ (π x)) P layer tree z i x :=
  tweakableHash_natural φ hpure hbind π _ _ _

theorem forsNode_natural (P : Bytes) (tree leaf c z i : Nat) (x : Bytes) :
    φ (forsNode π P tree leaf c z i x) = forsNode (fun x ↦ φ (π x)) P tree leaf c z i x :=
  tweakableHash_natural φ hpure hbind π _ _ _

theorem forsSign_natural (P S : Bytes) (tree leaf : Nat) (indices : List Nat) :
    φ (forsSign π P S tree leaf indices) = forsSign (fun x ↦ φ (π x)) P S tree leaf indices := by
  simp only [forsSign, hbind, hpure, foldlM_natural φ hpure hbind, secrets_natural φ hpure hbind,
    mapM_natural φ hpure hbind, merkleLevels_natural φ hpure hbind, forsNode_natural φ hpure hbind,
    tweakableHash_natural φ hpure hbind]

theorem forsPublicKeyFromSignature_natural (P : Bytes) (tree leaf : Nat) (indices : List Nat)
    (sig : Bytes) :
    φ (forsPublicKeyFromSignature π P tree leaf indices sig) =
      forsPublicKeyFromSignature (fun x ↦ φ (π x)) P tree leaf indices sig := by
  simp only [forsPublicKeyFromSignature, hbind, mapM_natural φ hpure hbind,
    tweakableHash_natural φ hpure hbind, climb_natural φ hpure hbind, forsNode_natural φ hpure hbind]

theorem messageDigest_natural (R P root message : Bytes) :
    φ (messageDigest π R P root message) = messageDigest (fun x ↦ φ (π x)) R P root message := by
  simp only [messageDigest, hbind, hpure, keccak_natural φ hpure hbind]

theorem keygen_natural (secretKey : SecretKey) :
    φ (keygen π secretKey) = keygen (fun x ↦ φ (π x)) secretKey := by
  simp only [keygen, keygenBytes, hbind, hpure, shake, shake256_natural φ hpure hbind,
    mapM_natural φ hpure hbind, wotsPublicKey_natural φ hpure hbind,
    merkleLevels_natural φ hpure hbind, treeNode_natural φ hpure hbind, bind_assoc]
  refine bind_congr fun o ↦ bind_congr fun leaves ↦ bind_congr fun kept ↦ ?_
  split
  · simp only [hbind, hpure, secrets_natural φ hpure hbind, foldlM_natural φ hpure hbind,
      treeNode_natural φ hpure hbind, bind_assoc]
  · simp only [hbind, hpure, foldlM_natural φ hpure hbind, treeNode_natural φ hpure hbind,
      bind_assoc]

theorem randomizer_natural (key : SigningKey) (message : Bytes) :
    ∀ (attempts R : Nat),
      φ (randomizer π key message attempts R) =
        randomizer (fun x ↦ φ (π x)) key message attempts R
  | 0, _ => hpure _
  | attempts + 1, R => by
    simp only [randomizer, hbind, messageDigest_natural φ hpure hbind]
    refine bind_congr fun d ↦ ?_
    split
    · exact hpure _
    · exact randomizer_natural key message attempts _

theorem signLayer_natural (key : SigningKey) (index layer : Nat) (M : Bytes) :
    φ (signLayer π key index layer M) = signLayer (fun x ↦ φ (π x)) key index layer M := by
  simp only [signLayer, hbind, wotsSign_natural φ hpure hbind]
  refine bind_congr fun r ↦ ?_
  rcases r with _ | wots
  · exact hpure _
  · dsimp only
    split
    · simp only [hbind, hpure, mapM_natural φ hpure hbind, wotsPublicKey_natural φ hpure hbind,
        merkleLevels_natural φ hpure hbind, treeNode_natural φ hpure hbind]
    · exact hpure _

theorem signWithKey_natural (key : SigningKey) (message : Message) :
    φ (signWithKey π key message) = signWithKey (fun x ↦ φ (π x)) key message := by
  rw [signWithKey, map_natural φ hpure hbind, signWithKey]
  congr 1
  simp only [signBytes]
  split
  · exact hpure _
  · simp only [hbind, keccak_natural φ hpure hbind, randomizer_natural φ hpure hbind]
    refine bind_congr fun o ↦ bind_congr fun r ↦ ?_
    rcases r with _ | ⟨R, index, indices⟩
    · exact hpure _
    · simp only [hbind, forsSign_natural φ hpure hbind]
      refine bind_congr fun fors ↦ ?_
      simp only [signLayer_natural φ hpure hbind]
      refine bind_congr fun r0 ↦ ?_
      rcases r0 with _ | ⟨sig0, M0⟩
      · exact hpure _
      · simp only [hbind, signLayer_natural φ hpure hbind]
        refine bind_congr fun r1 ↦ ?_
        rcases r1 with _ | ⟨sig1, M1⟩
        · exact hpure _
        · simp only [hbind, signLayer_natural φ hpure hbind]
          refine bind_congr fun r2 ↦ ?_
          rcases r2 with _ | ⟨sig2, M2⟩ <;> exact hpure _

theorem sign_natural (secretKey : SecretKey) (message : Message) :
    φ (sign π secretKey message) = sign (fun x ↦ φ (π x)) secretKey message := by
  simp only [sign, hbind, keygen_natural φ hpure hbind, signWithKey_natural φ hpure hbind]

theorem verifyLayer_natural (P : Bytes) (index layer : Nat) (M sig : Bytes) :
    φ (verifyLayer π P index layer M sig) = verifyLayer (fun x ↦ φ (π x)) P index layer M sig := by
  simp only [verifyLayer, hbind, wotsPublicKeyFromSignature_natural φ hpure hbind]
  refine bind_congr fun r ↦ ?_
  rcases r with _ | pk
  · exact hpure _
  · simp only [map_natural φ hpure hbind, climb_natural φ hpure hbind,
      treeNode_natural φ hpure hbind]

theorem verify_natural (publicKey : PublicKey) (message : Message) (signature : Signature) :
    φ (verify π publicKey message signature) =
      verify (fun x ↦ φ (π x)) publicKey message signature := by
  simp only [verify, verifyBytes]
  split
  · exact hpure _
  · simp only [hbind, messageDigest_natural φ hpure hbind]
    refine bind_congr fun d ↦ ?_
    simp only [forsPublicKeyFromSignature_natural φ hpure hbind]
    refine bind_congr fun M ↦ ?_
    simp only [verifyLayer_natural φ hpure hbind]
    refine bind_congr fun r0 ↦ ?_
    rcases r0 with _ | M0
    · exact hpure _
    · simp only [hbind, verifyLayer_natural φ hpure hbind]
      refine bind_congr fun r1 ↦ ?_
      rcases r1 with _ | M1
      · exact hpure _
      · simp only [hbind, verifyLayer_natural φ hpure hbind]
        refine bind_congr fun r2 ↦ ?_
        rcases r2 with _ | M2 <;> exact hpure _

end Natural

/-! ## The statement's scheme read in VCVio -/

namespace RandomPermutationModel

open Rpm

theorem toProbComp_sampleSecretKey : sampleSecretKey.toProbComp =ᵈ sampleSecretKeyVcv := by
  rw [sampleSecretKey, Coins.toProbComp_map, sampleSecretKeyVcv]
  exact (SufCma.uniformBytes_evalDistEq 32).map _

theorem toOracleComp_generateKeys (secretKey : SecretKey) :
    toOracleComp (sufCmaScheme.generateKeys secretKey) = sufCmaSchemeVcv.generateKeys secretKey := by
  simp only [sufCmaScheme, sufCmaSchemeVcv, toOracleComp_map]
  rw [keygen_natural (fun x ↦ toOracleComp x) toOracleComp_pure toOracleComp_bind]
  simp only [toOracleComp_queryPermutation]

theorem toOracleComp_sign (secretKey : SecretKey) (message : Message) :
    toOracleComp (sufCmaScheme.sign secretKey message) = sufCmaSchemeVcv.sign secretKey message := by
  simp only [sufCmaScheme, sufCmaSchemeVcv]
  rw [sign_natural (fun x ↦ toOracleComp x) toOracleComp_pure toOracleComp_bind]
  simp only [toOracleComp_queryPermutation]

theorem toOracleComp_verify (publicKey : PublicKey) (forgery : Forgery) :
    toOracleComp (sufCmaScheme.verify publicKey forgery) = sufCmaSchemeVcv.verify publicKey forgery := by
  simp only [sufCmaScheme, sufCmaSchemeVcv]
  rw [verify_natural (fun x ↦ toOracleComp x) toOracleComp_pure toOracleComp_bind]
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
