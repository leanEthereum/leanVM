module

public import Sphincs.Security
public import LeanSphincs.Proof.Rpm.Correctness

/-!
# Correctness of leanSPHINCS

For any pure permutation function `π : KeccakState → KeccakState`, every signature returned by
`Sphincs.sign` (or `Sphincs.signWithKey`) under the key pair from `Sphincs.keygen` is accepted by
`Sphincs.verify` (`verify_keygen_signWithKey`, `verify_keygen_sign`). Specializing `π` to
`LeanVM.Semantics.keccakF1600` gives correctness of `Sphincs.verifyWithKeccak`
(`verifyWithKeccak_keygen_sign`).

The proof composes the bridges already established for the security proof:
- `Sphincs.Hashes` equates the statement's Keccak-256 and SHAKE256 sponges over `π` with
  `leanSphincs.Spec.Gen`'s hashes (`hashesOfFn π`);
- `leanSphincs.Spec.keygen_bridge`, `sign_bridge`, and `verify_bridge` connect the byte-level
  algorithms to the typed scheme over fixed hash functions;
- `leanSphincs.Rpm.verify_of_sign_fixed` proves that every returned signature verifies.
-/

@[expose] public section

namespace Sphincs.Correctness

open OracleComp OracleSpec
open LeanVM.Semantics (KeccakState keccakF1600)
open leanSphincs leanSphincs.Rpm leanSphincs.Spec

/-! ## Hashes over an arbitrary pure permutation function -/

/-- Keccak-256 and SHAKE256 over a pure state transition `π`, as `Gen`'s hashes in `Id`. -/
def hashesOfFn (π : KeccakState → KeccakState) : Hashes Id where
  keccak256 data :=
    leanSphincs.Keccak.digestBytes <$> leanSphincs.Keccak.keccak256With (m := Id) π data
  shake256 data length :=
    Vector.toList <$> leanSphincs.Keccak.shake256With (m := Id) π data length

/-- The proofs' Keccak-256 over a pure state transition `π`. -/
def keccakOfFn [Params] (π : KeccakState → KeccakState) : QueryImpl HashSpec Id :=
  fun m ↦ twoHashFn π (.inl m)

/-- The proofs' SHAKE256 table over a pure state transition `π`. -/
noncomputable def shakeOfFn [Params] (π : KeccakState → KeccakState) : HashInput → ShakeOutput :=
  tableFn π

theorem keccakOfFn_eq [Params] (π : KeccakState → KeccakState) (x : HashInput) :
    keccakOfFn π x = keccakReading (leanSphincs.Keccak.Digest256.toBytes
      (Id.run (leanSphincs.Keccak.keccak256With (fun x ↦ (pure (π x) : Id KeccakState)) x))) := by
  simp only [keccakOfFn, twoHashFn, twoHashFwd, leanSphincs.Keccak.keccak256With, simulateQ_map,
    simulateQ_bind, simulateQ_pure, Transfer.simulateQ_absorbWith, simulateQ_spec_query, fnImpl]
  rfl

private theorem hashesAgree_ofFn' [Params] (π : KeccakState → KeccakState) :
    HashesAgree (hashesOfFn π) (keccakOfFn π) (shakeOfFn π) := by
  refine ⟨fun x ↦ ?_, fun x length hlen ↦ ?_⟩
  · rw [keccakOfFn_eq]
    refine (bytesLE_eq_of_toNat (n := 32) _ _ ?_ ?_).symm
    · exact Vector.length_toList (xs := leanSphincs.Keccak.Digest256.toBytes _)
    · show (Transfer.digestBytesEquivBitVec _).toNat = _
      rw [Transfer.digestBytesEquivBitVec_apply, BitVec.toNat_ofNat]
      refine Nat.mod_eq_of_lt ?_
      have h := foldr_bytes_lt (leanSphincs.Keccak.Digest256.toBytes
        (Id.run (leanSphincs.Keccak.keccak256With (fun x ↦ (pure (π x) : Id KeccakState)) x))).toList
      rw [Vector.length_toList] at h
      exact h
  · have htable : bytesLE shakeBytes (shakeOfFn π x) =
        (Id.run (leanSphincs.Keccak.shake256With (fun x ↦ (π x : Id KeccakState)) x shakeBytes)).toList :=
      bytesLE_eq_of_toNat _ _ (Vector.length_toList ..) (bytesEquivBitVec_toNat shakeBytes _)
    rw [htable]
    exact (shake256With_id_take _ x hlen).symm

/-- The spec's sponges over `π` agree with the proofs' fixed hash functions over `π`. -/
theorem hashesAgree_ofFn (p : Profile) (π : KeccakState → KeccakState) :
    @HashesAgree p.params (hashesOfFn π) (@keccakOfFn p.params π) (@shakeOfFn p.params π) :=
  @hashesAgree_ofFn' p.params π

/-! ## Statement algorithms equal `Gen` over matching hashes -/

section GenEq

variable {F : Type → Type} [Monad F] [LawfulMonad F]
  (π : KeccakState → F KeccakState) (H : Hashes F)
  (hkeccak : ∀ data, keccak π data = H.keccak256 data)
  (hshake : ∀ data length, HashSig.OverPermutation.shake256 π data length = H.shake256 data length)

include hkeccak in
private theorem tweakableHash_gen (P address x : HashInput) :
    tweakableHash π P address x = Gen.th H P address x := by
  simp only [tweakableHash, Gen.th, hkeccak]
  rfl

include hshake in
private theorem secrets_gen (P S : HashInput) (count : Nat) (address : HashInput) :
    secrets π P S count address = Gen.secrets H P S count address := by
  simp only [secrets, Gen.secrets, hshake, SpecEq.chunks_valueBytes]
  rfl

private theorem merkleLevels_gen (node : Nat → Nat → HashInput → F HashInput) :
    ∀ (height : Nat) (leaves : List HashInput),
      merkleLevels node height leaves = Gen.merkle node height leaves
  | 0, _ => rfl
  | height + 1, leaves => by
    simp only [merkleLevels, Gen.merkle, merkleLevels_gen node height leaves]

private theorem climb_gen (node : Nat → Nat → HashInput → F HashInput) (value : HashInput)
    (index : Nat) (path : List HashInput) :
    climb node value index path = Gen.climb node value index path := rfl

include hkeccak in
private theorem chain_gen (P : HashInput) (layer tree leaf i : Nat) (value : HashInput)
    (start stop : Nat) :
    chain π P layer tree leaf i value start stop =
      Gen.chain H P layer tree leaf i value start stop := by
  simp only [chain, Gen.chain, tweakableHash_gen π H hkeccak]
  rfl

include hkeccak in
private theorem digits_gen (P : HashInput) (layer tree leaf : Nat) (M counter : HashInput) :
    digits π P layer tree leaf M counter = Gen.digits H P layer tree leaf M counter := by
  simp only [digits, Gen.digits, hkeccak]
  rfl

include hshake in
private theorem wotsSecrets_gen (P S : HashInput) (layer tree leaf : Nat) :
    wotsSecrets π P S layer tree leaf = Gen.wotsSecrets H P S layer tree leaf := by
  simp only [wotsSecrets, Gen.wotsSecrets, secrets_gen π H hshake]
  rfl

include hkeccak hshake in
private theorem wotsPublicKey_gen (P S : HashInput) (layer tree leaf : Nat) :
    wotsPublicKey π P S layer tree leaf = Gen.wotsPk H P S layer tree leaf := by
  simp only [wotsPublicKey, Gen.wotsPk, wotsSecrets_gen π H hshake, chain_gen π H hkeccak,
    tweakableHash_gen π H hkeccak]
  rfl

include hkeccak in
private theorem wotsCounter_gen (P : HashInput) (layer tree leaf : Nat) (M : HashInput) :
    ∀ (attempts c : Nat),
      wotsCounter π P layer tree leaf M attempts c =
        Gen.wotsCounter H P layer tree leaf M attempts c
  | 0, _ => rfl
  | attempts + 1, c => by
    simp only [wotsCounter, Gen.wotsCounter, digits_gen π H hkeccak,
      wotsCounter_gen P layer tree leaf M attempts]
    rfl

include hkeccak hshake in
private theorem wotsSign_gen (P S : HashInput) (layer tree leaf : Nat) (M : HashInput) :
    wotsSign π P S layer tree leaf M = Gen.wotsSign H P S layer tree leaf M := by
  simp only [wotsSign, Gen.wotsSign, wotsCounter_gen π H hkeccak, wotsSecrets_gen π H hshake,
    chain_gen π H hkeccak]
  rfl

include hkeccak in
private theorem wotsPublicKeyFromSignature_gen (P : HashInput) (layer tree leaf : Nat)
    (M sig : HashInput) :
    wotsPublicKeyFromSignature π P layer tree leaf M sig =
      Gen.wotsPkFromSig H P layer tree leaf M sig := by
  simp only [wotsPublicKeyFromSignature, Gen.wotsPkFromSig, digits_gen π H hkeccak,
    chain_gen π H hkeccak, tweakableHash_gen π H hkeccak, SpecEq.chunks_valueBytes]
  rfl

include hkeccak in
private theorem treeNode_gen (P : HashInput) (layer tree : Nat) :
    treeNode π P layer tree = Gen.treeNode H P layer tree := by
  funext z i x
  exact tweakableHash_gen π H hkeccak _ _ _

include hkeccak in
private theorem forsNode_gen (P : HashInput) (tree leaf c : Nat) :
    forsNode π P tree leaf c = Gen.forsNode H P tree leaf c := by
  funext z i x
  exact tweakableHash_gen π H hkeccak _ _ _

include hkeccak hshake in
private theorem forsSign_gen (P S : HashInput) (tree leaf : Nat) (indices : List Nat) :
    forsSign π P S tree leaf indices = Gen.forsSign H P S tree leaf indices := by
  simp only [forsSign, Gen.forsSign, forsNode_gen π H hkeccak, secrets_gen π H hshake,
    merkleLevels_gen, tweakableHash_gen π H hkeccak]
  rfl

include hkeccak in
private theorem forsPublicKeyFromSignature_gen (P : HashInput) (tree leaf : Nat)
    (indices : List Nat) (sig : HashInput) :
    forsPublicKeyFromSignature π P tree leaf indices sig =
      Gen.forsPkFromSig H P tree leaf indices sig := by
  simp only [forsPublicKeyFromSignature, Gen.forsPkFromSig, forsNode_gen π H hkeccak, climb_gen,
    tweakableHash_gen π H hkeccak, SpecEq.chunks_valueBytes, SpecEq.chunks_opening]
  rfl

include hkeccak in
private theorem messageDigest_gen (R P root message : HashInput) :
    messageDigest π R P root message = Gen.digest H R P root message := by
  simp only [messageDigest, Gen.digest, messageDigestInput, hkeccak, SpecEq.messageFrame_eq]
  rfl

include hkeccak hshake in
private theorem keygenBytes_gen (S : HashInput) :
    (fun keys ↦ (keys.1, keys.2.toSpec)) <$> keygenBytes π S = Gen.keygen H S keptHeight := by
  simp only [keygenBytes, Gen.keygen, hshake, SpecEq.schemeTag_eq, treeNode_gen π H hkeccak,
    wotsPublicKey_gen π H hkeccak hshake, merkleLevels_gen, map_bind, show topHeight = 18 from rfl]
  refine bind_congr fun o ↦ bind_congr fun leaves ↦ bind_congr fun kept ↦ ?_
  simp only [show keptHeight < 18 from by decide, ↓reduceIte, secrets_gen π H hshake, map_pure]
  rfl

include hkeccak in
private theorem randomizer_gen (key : SigningKey) (message : HashInput) :
    ∀ (attempts R : Nat),
      randomizer π key message attempts R = Gen.randomizer H key.toSpec message attempts R
  | 0, _ => rfl
  | attempts + 1, R => by
    simp only [randomizer, Gen.randomizer, messageDigest_gen π H hkeccak,
      randomizer_gen key message attempts]
    rfl

include hkeccak hshake in
private theorem signLayer_gen (key : SigningKey) (index layer : Nat) (M : HashInput) :
    signLayer π key index layer M = Gen.signLayer H key.toSpec index layer M := by
  simp only [signLayer, Gen.signLayer, wotsSign_gen π H hkeccak hshake,
    wotsPublicKey_gen π H hkeccak hshake, merkleLevels_gen, treeNode_gen π H hkeccak]
  rfl

include hkeccak hshake in
private theorem signBytes_gen (key : SigningKey) (message : HashInput) :
    signBytes π key message = Gen.sign H key.toSpec message := by
  simp only [signBytes, Gen.sign, hkeccak, SpecEq.messageFrame_eq, randomizer_gen π H hkeccak,
    forsSign_gen π H hkeccak hshake, signLayer_gen π H hkeccak hshake]
  rfl

include hkeccak in
private theorem verifyLayer_gen (P : HashInput) (index layer : Nat) (M sig : HashInput) :
    verifyLayer π P index layer M sig = Gen.verifyLayer H P index layer M sig := by
  simp only [verifyLayer, Gen.verifyLayer, wotsPublicKeyFromSignature_gen π H hkeccak, climb_gen,
    treeNode_gen π H hkeccak, SpecEq.chunks_valueBytes]
  rfl

include hkeccak in
private theorem verifyBytes_gen (pk message sig : HashInput) :
    verifyBytes π pk message sig = Gen.verify H pk message sig := by
  simp only [verifyBytes, Gen.verify, messageDigest_gen π H hkeccak,
    forsPublicKeyFromSignature_gen π H hkeccak, verifyLayer_gen π H hkeccak]
  rfl

include hkeccak hshake in
private theorem keygen_gen (secretKey : SecretKey) :
    keygen π secretKey =
      (fun keys ↦ (PublicKey.ofBytes keys.1, SpecEq.ofSpec keys.2)) <$>
        Gen.keygen H secretKey.bytes.toList keptHeight := by
  have h : keygenBytes π secretKey.bytes.toList =
      (fun keys ↦ (keys.1, SpecEq.ofSpec keys.2)) <$>
        Gen.keygen H secretKey.bytes.toList keptHeight := by
    rw [← keygenBytes_gen π H hkeccak hshake, Functor.map_map]
    simp [SpecEq.ofSpec_toSpec]
  simp only [keygen, h, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  rfl

include hkeccak hshake in
private theorem signWithKey_gen (key : SigningKey) (message : HashSig.Message) :
    signWithKey π key message =
      Option.map Signature.ofBytes <$> Gen.sign H key.toSpec message.bytes.toList := by
  simp only [signWithKey, signBytes_gen π H hkeccak hshake]

include hkeccak in
private theorem verify_gen (pk : PublicKey) (message : HashSig.Message) (sig : Signature) :
    verify π pk message sig =
      Gen.verify H pk.bytes.toList message.bytes.toList sig.bytes.toList := by
  simp only [verify, verifyBytes_gen π H hkeccak]

end GenEq

/-! ## Correctness of leanSPHINCS -/

private theorem Signature.toList_ofBytes {bytes : Bytes} (h : bytes.length = signatureByteCount) :
    (Signature.ofBytes bytes).bytes.toList = bytes := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 ↦ ?_
  simp [Signature.ofBytes, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

private theorem encSignature_length_of_shape [Params] (hs : Shape) (sig : leanSphincs.Signature) :
    (encSignature sig).length = SIG := by
  simp only [encSignature, signature_size, hashBytes_eq, numChains_eq, hs.numLayers_eq,
    hs.totalHeight_eq, hs.forsTrees_eq, hs.forsHeight_eq]
  decide

private theorem encSignature_length (p : Profile) (sig : @leanSphincs.Signature p.params) :
    (@encSignature p.params sig).length = signatureByteCount := by
  rw [signatureByteCount_eq]
  exact @encSignature_length_of_shape p.params p.shape sig

private theorem id_run_map_eq {α β : Type} (g : α → β) (x : Id α) :
    Id.run (g <$> x) = g (Id.run x) := rfl

private theorem id_run_bind_eq {α β : Type} (x : Id α) (g : α → Id β) :
    Id.run (x >>= g) = Id.run (g (Id.run x)) := rfl

private theorem verify_keygen_signWithKey_of (p : Profile) (hp : keptHeight = p.b)
    (π : KeccakState → KeccakState)
    (secretKey : SecretKey) (message : HashSig.Message) (signature : Signature)
    (hsign : Id.run (signWithKey (m := Id) π
      (Id.run (keygen (m := Id) π secretKey)).2 message) = some signature) :
    Id.run (verify (m := Id) π (Id.run (keygen (m := Id) π secretKey)).1 message signature) =
      true := by
  let _ : Params := p.params
  let f := @keccakOfFn p.params π
  let T := @shakeOfFn p.params π
  have hH := hashesAgree_ofFn p π
  have hkeccak : ∀ data, keccak (m := Id) π data = (hashesOfFn π).keccak256 data :=
    Hashes.keccak_eq (m := Id) π
  have hshake : ∀ data length,
      HashSig.OverPermutation.shake256 (m := Id) π data length =
        (hashesOfFn π).shake256 data length :=
    Hashes.shake_eq (m := Id) π
  have hk := keygen_bridge p (hashesOfFn π) f T hH (decSeed secretKey.bytes)
  rw [encSeed_decSeed] at hk
  have hkg : Id.run (keygen (m := Id) π secretKey) =
      (PublicKey.ofBytes (@encPublicKey p.params
          (@Seeded.keygenFromSeed p.params Id _ (idHash f)
            (@idShake p.params T) (decSeed secretKey.bytes)).1),
       SpecEq.ofSpec (@encSecretKey p.params p.b
          (@Seeded.keygenFromSeed p.params Id _ (idHash f)
            (@idShake p.params T) (decSeed secretKey.bytes)).2)) := by
    have hkg' := congrArg Id.run (keygen_gen (F := Id) π (hashesOfFn π) hkeccak hshake secretKey)
    rw [id_run_map_eq, hp] at hkg'
    have hk' := congrArg Id.run hk
    rw [hkg', hk']
    rfl
  rw [hkg] at hsign ⊢
  dsimp only at hsign ⊢
  have hsk : (SpecEq.ofSpec (@encSecretKey p.params p.b
      (@Seeded.keygenFromSeed p.params Id _ (idHash f)
        (@idShake p.params T) (decSeed secretKey.bytes)).2)).toSpec =
      @encSecretKey p.params p.b
        (@Seeded.keygenFromSeed p.params Id _ (idHash f)
          (@idShake p.params T) (decSeed secretKey.bytes)).2 :=
    SpecEq.toSpec_ofSpec _ hp.symm
  have hs := sign_bridge p (hashesOfFn π) f T hH (decSeed secretKey.bytes)
    (decMessage message.bytes)
  rw [encMessage_decMessage_bytes] at hs
  have hsb : Id.run (signWithKey (m := Id) π
      (SpecEq.ofSpec (@encSecretKey p.params p.b
        (@Seeded.keygenFromSeed p.params Id _ (idHash f)
          (@idShake p.params T) (decSeed secretKey.bytes)).2)) message) =
      Option.map (Signature.ofBytes ∘ @encSignature p.params)
        (@Seeded.sign p.params Id _ (idHash f) (@idShake p.params T)
          (@Seeded.keygenFromSeed p.params Id _ (idHash f)
            (@idShake p.params T) (decSeed secretKey.bytes)).2
          (decMessage message.bytes)) := by
    have hsb' := congrArg Id.run (signWithKey_gen (F := Id) π (hashesOfFn π) hkeccak hshake
      (SpecEq.ofSpec (@encSecretKey p.params p.b
        (@Seeded.keygenFromSeed p.params Id _ (idHash f)
          (@idShake p.params T) (decSeed secretKey.bytes)).2)) message)
    rw [id_run_map_eq, hsk] at hsb'
    have hs' := congrArg Id.run hs
    rw [hsb', hs']
    exact Option.map_map _ _ _
  rw [hsb] at hsign
  cases htyped : @Seeded.sign p.params Id _ (idHash f)
      (@idShake p.params T)
      (@Seeded.keygenFromSeed p.params Id _ (idHash f)
        (@idShake p.params T) (decSeed secretKey.bytes)).2
      (decMessage message.bytes) with
  | none =>
    rw [htyped] at hsign
    cases hsign
  | some sigTyped =>
    rw [htyped] at hsign
    simp only [Option.map_some, Function.comp_apply, Option.some.injEq] at hsign
    subst hsign
    have hv := verify_bridge p (hashesOfFn π) f T hH
      (@Seeded.keygenFromSeed p.params Id _ (idHash f)
        (@idShake p.params T) (decSeed secretKey.bytes)).1
      (decMessage message.bytes) sigTyped
    rw [encMessage_decMessage_bytes] at hv
    have hvb' := congrArg Id.run (verify_gen (F := Id) π (hashesOfFn π) hkeccak
      (PublicKey.ofBytes (@encPublicKey p.params
        (@Seeded.keygenFromSeed p.params Id _ (idHash f)
          (@idShake p.params T) (decSeed secretKey.bytes)).1))
      message (Signature.ofBytes (@encSignature p.params sigTyped)))
    have hv' := congrArg Id.run hv
    rw [hvb', PublicKey.toList_ofBytes (encPublicKey_length p _),
      Signature.toList_ofBytes (encSignature_length p sigTyped), hv']
    exact verify_of_sign_fixed f T (decSeed secretKey.bytes) (decMessage message.bytes) sigTyped
      htyped

/-- **Correctness of leanSPHINCS with an expanded signing key over any pure permutation `π`**:
the public key returned by `keygen` verifies every signature returned by `signWithKey` using the
accompanying signing key. -/
theorem verify_keygen_signWithKey (π : KeccakState → KeccakState)
    (secretKey : SecretKey) (message : HashSig.Message) (signature : Signature)
    (hsign : Id.run (signWithKey (m := Id) π
      (Id.run (keygen (m := Id) π secretKey)).2 message) = some signature) :
    Id.run (verify (m := Id) π (Id.run (keygen (m := Id) π secretKey)).1 message signature) =
      true :=
  verify_keygen_signWithKey_of .standard rfl π secretKey message signature hsign

/-- **Correctness of leanSPHINCS over any pure permutation `π`**: the public key returned by
`keygen` verifies every signature returned by `sign`. -/
theorem verify_keygen_sign (π : KeccakState → KeccakState)
    (secretKey : SecretKey) (message : HashSig.Message) (signature : Signature)
    (hsign : Id.run (sign (m := Id) π secretKey message) = some signature) :
    Id.run (verify (m := Id) π (Id.run (keygen (m := Id) π secretKey)).1 message signature) =
      true := by
  rw [sign, id_run_bind_eq] at hsign
  exact verify_keygen_signWithKey π secretKey message signature hsign

/-- **Correctness of leanSPHINCS over Keccak-f[1600]**: `verifyWithKeccak` accepts every signature
returned by `sign` under the public key returned by `keygen`. -/
theorem verifyWithKeccak_keygen_sign (secretKey : SecretKey) (message : HashSig.Message)
    (signature : Signature)
    (hsign : Id.run (sign (m := Id) keccakF1600 secretKey message) = some signature) :
    verifyWithKeccak (Id.run (keygen (m := Id) keccakF1600 secretKey)).1 message signature = true :=
  verify_keygen_sign keccakF1600 secretKey message signature hsign

end Sphincs.Correctness

end
