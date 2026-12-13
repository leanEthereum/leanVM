module

public import LeanXmss.WithHash
public import HashSignatures.AdvBudget

@[expose] public section

/-!
# The statement's leanXMSS is the hash-query form, the hash over `π`

The statement's leanXMSS hashes with Keccak-256 over the permutation it is given
(`HashSig.OverPermutation.keccakHash`); the proofs' form queries a hash (`LeanXmss.WithHash`). With
the model's permutation `π`, the statement's algorithms are the hash-query ones with each query
answered by Keccak-256 over `π` (`SufCma.schemeHashOverPermutation`):
`LeanXmss.RandomPermutationModel.overPermutation_generateKeys`, `overPermutation_sign`,
`overPermutation_verify`: `schemeWithHashFromSeed` (`schemeWithHash` with the seed as the key) so
answered generates, signs and verifies on the fields as the statement does, each algorithm by its
simulation lemma (`simulateQ_verifyWithHash`, …).
-/

open OracleComp OracleSpec

namespace LeanXmss

open HashSig

open Common Common.SufCma

/-! ## The combinators commute with a simulation -/

section Combinators

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
  (impl : QueryImpl spec (OracleComp spec'))

open Verification HashSig.OverPermutation

theorem simulateQ_sequenceFin {α : Type} {n : ℕ} (c : Fin n → OracleComp spec α) :
    simulateQ impl (sequenceFin c) = sequenceFin fun i ↦ simulateQ impl (c i) :=
  sequenceFin_natural (fun x ↦ simulateQ impl x) (fun _ ↦ simulateQ_pure ..)
    (fun _ _ ↦ simulateQ_bind ..) c

theorem simulateQ_walkChain {top : ℕ} (step : Fin top → Digest → OracleComp spec Digest)
    (start steps : ℕ) (value : Digest) :
    simulateQ impl (walkChain step start steps value) =
      walkChain (fun t v ↦ simulateQ impl (step t v)) start steps value :=
  walkChain_natural (fun x ↦ simulateQ impl x) (fun _ ↦ simulateQ_pure ..)
    (fun _ _ ↦ simulateQ_bind ..) step start steps value

theorem simulateQ_foldPath (node : ℕ → ℕ → HashInput → OracleComp spec Digest) (idx : ℕ)
    (path : ℕ → Digest) (levels : ℕ) (value : Digest) :
    simulateQ impl (foldPath node idx path levels value) =
      foldPath (fun l i x ↦ simulateQ impl (node l i x)) idx path levels value :=
  foldPath_natural (fun x ↦ simulateQ impl x) (fun _ ↦ simulateQ_pure ..)
    (fun _ _ ↦ simulateQ_bind ..) node idx path levels value

theorem simulateQ_buildTree (leaf : ℕ → OracleComp spec Digest)
    (node : ℕ → ℕ → HashInput → OracleComp spec Digest) (level index : ℕ) :
    simulateQ impl (buildTree leaf node level index) =
      buildTree (fun i ↦ simulateQ impl (leaf i)) (fun l i x ↦ simulateQ impl (node l i x))
        level index :=
  buildTree_natural (fun x ↦ simulateQ impl x) (fun _ _ ↦ simulateQ_bind ..) leaf node level
    index

end Combinators

/-! ## leanXMSS's algorithms -/

local notation "σ" => Common.TwoHash.twoHashOverPermutation digestBytesEquivBitVec
  ShakeRead.bytes shakeOutputOf

-- The elaborator would otherwise evaluate the digit sum of `Codeword.Valid` when it reduces a
-- `match` on a decoded digest.
attribute [local irreducible] Codeword.decode

namespace Verification

open HashSig.OverPermutation

theorem simulateQ_oracleHashWithHash (input : HashInput) :
    simulateQ σ (oracleHashWithHash (m := OracleComp TwoHash) input) =
      keccakHash queryPermutation input := by
  rw [oracleHashWithHash, KeyGenerationAndSigning.simulateQ_hashQuery, keccakHash]
  refine congrArg (· <$> _) (funext fun digest ↦ ?_)
  simp only [digestBytesEquivBitVec_apply, Common.Digest256.toBytes,
    Vector.toList]

theorem simulateQ_thWithHash (parameter : PublicParameter) (address payload : HashInput) :
    simulateQ σ (thWithHash (m := OracleComp TwoHash) parameter address payload) =
      th queryPermutation parameter address payload := by
  simp only [thWithHash, th, simulateQ_bind, simulateQ_pure, simulateQ_oracleHashWithHash]

theorem simulateQ_tweakableHashWithHash (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    simulateQ σ (tweakableHashWithHash (m := OracleComp TwoHash) parameter domain payload) =
      tweakableHash queryPermutation parameter domain payload :=
  simulateQ_thWithHash _ _ _

theorem simulateQ_chainWalkWithHash (parameter : PublicParameter) (key : LeafIndex)
    (chainIdx : ChainIndex) (start steps : ℕ) (value : Digest) :
    simulateQ σ (chainWalkWithHash (m := OracleComp TwoHash) parameter key chainIdx start steps
      value) = chainWalk queryPermutation parameter key chainIdx start steps value := by
  simp only [chainWalkWithHash, chainWalk, simulateQ_walkChain, simulateQ_tweakableHashWithHash]

theorem simulateQ_recoverChainWithHash (parameter : PublicParameter) (key : LeafIndex)
    (chainIdx : ChainIndex) (digit : WinternitzDigit) (value : Digest) :
    simulateQ σ (recoverChainWithHash (m := OracleComp TwoHash) parameter key chainIdx digit
      value) = recoverChain queryPermutation parameter key chainIdx digit value :=
  simulateQ_chainWalkWithHash _ _ _ _ _ _

theorem simulateQ_leafHashWithHash (parameter : PublicParameter) (key : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    simulateQ σ (leafHashWithHash (m := OracleComp TwoHash) parameter key endpoints) =
      leafHash queryPermutation parameter key endpoints :=
  simulateQ_tweakableHashWithHash _ _ _

theorem simulateQ_messageDigestWithHash (parameter : PublicParameter) (root : Digest)
    (key : LeafIndex) (message : Message) (randomness : Randomizer) :
    simulateQ σ (messageDigestWithHash (m := OracleComp TwoHash) parameter root key message
      randomness) = messageDigest queryPermutation parameter root key message randomness := by
  simp only [messageDigestWithHash, messageDigest, simulateQ_bind, simulateQ_pure,
    simulateQ_oracleHashWithHash]

theorem simulateQ_otsLeafWithHash (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomness : Randomizer) (values : ChainIndex → Digest) :
    simulateQ σ (otsLeafWithHash (m := OracleComp TwoHash) parameter root key message randomness
      values) = otsLeaf queryPermutation parameter root key message randomness values := by
  simp only [otsLeafWithHash, otsLeaf, simulateQ_bind, simulateQ_messageDigestWithHash]
  congr 1; funext digest
  rcases Codeword.decode digest with _ | encoding
  · simp
  · simp only [simulateQ_bind, simulateQ_sequenceFin, simulateQ_recoverChainWithHash,
      simulateQ_leafHashWithHash, simulateQ_pure]

theorem simulateQ_treeFoldWithHash (parameter : PublicParameter) (key : LeafIndex)
    (path : Fin logLifetime → Digest) (levels : ℕ) (value : Digest) :
    simulateQ σ (treeFoldWithHash (m := OracleComp TwoHash) parameter key path levels value) =
      treeFold queryPermutation parameter key path levels value := by
  simp only [treeFoldWithHash, treeFold, simulateQ_foldPath, simulateQ_tweakableHashWithHash]

theorem simulateQ_verifyWithHash (publicKey : PublicKeyFields) (message : Message)
    (signature : SignatureFields) :
    simulateQ σ (verifyWithHash (m := OracleComp TwoHash) publicKey message signature) =
      verifyFields queryPermutation publicKey message signature := by
  simp only [verifyWithHash, verifyFields, simulateQ_bind, simulateQ_otsLeafWithHash]
  congr 1; funext leaf
  rcases leaf with _ | leaf
  · simp
  · simp only [simulateQ_bind, simulateQ_treeFoldWithHash, simulateQ_pure]

end Verification

namespace KeyGenerationAndSigning

open Verification HashSig.OverPermutation


theorem simulateQ_shakeWithHash (input : HashInput) (read : ShakeRead) :
    simulateQ σ (shakeWithHash (m := OracleComp TwoHash) input read) =
      shakeOutputOf read <$> shake256 queryPermutation input read.bytes := by
  rw [shakeWithHash, simulateQ_shakeQuery]
  rfl

theorem simulateQ_deriveKeysWithHash (secretKey : SecretKey) :
    simulateQ σ (deriveKeysWithHash (m := OracleComp TwoHash) secretKey) =
      deriveKeys queryPermutation secretKey := by
  simp only [deriveKeysWithHash, deriveKeys, simulateQ_map, simulateQ_shakeWithHash,
    Functor.map_map, bind_pure_comp]
  refine shake256_map_congr _ _ _ _ _ fun bytes hbytes ↦ ?_
  have h := take_toList_shakeOutputOf ShakeRead.keys bytes (by
    rw [hbytes]; simp [ShakeRead.bytes, chainCount])
  simp only [keysOfOutput, ← hbytes, h]

theorem simulateQ_otsSecretsWithHash (parameter : PublicParameter) (key : LeafIndex)
    (secretKey : SecretKey) :
    simulateQ σ (otsSecretsWithHash (m := OracleComp TwoHash) parameter key secretKey) =
      otsSecrets queryPermutation parameter key secretKey := by
  simp only [otsSecretsWithHash, otsSecrets, simulateQ_map, simulateQ_shakeWithHash,
    Functor.map_map, bind_pure_comp]
  refine shake256_map_congr _ _ _ _ _ fun bytes hbytes ↦ ?_
  show digestsOfPayload chainCount (shakeOutputOf _ bytes).toList = digestsOfPayload chainCount bytes
  rw [toList_shakeOutputOf_of_length _ _ hbytes]

theorem simulateQ_oneTimePublicKeyWithHash (parameter : PublicParameter) (key : LeafIndex)
    (secretKey : SecretKey) :
    simulateQ σ (oneTimePublicKeyWithHash (m := OracleComp TwoHash) parameter key secretKey) =
      oneTimePublicKey queryPermutation parameter key secretKey := by
  simp only [oneTimePublicKeyWithHash, oneTimePublicKey, simulateQ_bind, simulateQ_sequenceFin,
    simulateQ_otsSecretsWithHash, simulateQ_chainWalkWithHash]

theorem simulateQ_otsSignFromWithHash (parameter : PublicParameter) (root : Digest)
    (key : LeafIndex) (secretKey : SecretKey) (message : Message) (base : Randomizer) :
    ∀ attempts trial : ℕ,
      simulateQ σ (otsSignFromWithHash (m := OracleComp TwoHash) parameter root key secretKey
        message base attempts trial) =
        otsSignFrom queryPermutation parameter root key secretKey message base attempts trial
  | 0, _ => by simp [otsSignFromWithHash_zero, otsSignFrom_zero]
  | attempts + 1, trial => by
    simp only [otsSignFromWithHash_succ, otsSignFrom_succ, simulateQ_bind,
      simulateQ_messageDigestWithHash]
    congr 1; funext digest
    rcases Codeword.decode digest with _ | encoding
    · exact simulateQ_otsSignFromWithHash parameter root key secretKey message base attempts _
    · simp only [simulateQ_bind, simulateQ_pure, simulateQ_otsSecretsWithHash,
        simulateQ_sequenceFin, simulateQ_chainWalkWithHash]

theorem simulateQ_randomizerBaseWithHash (prfKey : List UInt8) (parameter : PublicParameter)
    (message : Message) (key : LeafIndex) :
    simulateQ σ (randomizerBaseWithHash (m := OracleComp TwoHash) prfKey parameter message key) =
      randomizerBaseOf queryPermutation prfKey parameter message key := by
  simp only [randomizerBaseWithHash, randomizerBaseOf, randomizerInput, simulateQ_bind,
    simulateQ_pure, simulateQ_oracleHashWithHash]

theorem simulateQ_otsSignWithHash (parameter : PublicParameter) (prfKey : List UInt8)
    (root : Digest) (key : LeafIndex) (secretKey : SecretKey) (message : Message) :
    simulateQ σ (otsSignWithHash (m := OracleComp TwoHash) parameter prfKey root key secretKey
      message) = otsSign queryPermutation parameter prfKey root key secretKey message := by
  simp only [otsSignWithHash, otsSign, simulateQ_bind, simulateQ_randomizerBaseWithHash,
    simulateQ_otsSignFromWithHash]

theorem simulateQ_treeNodeWithHash (parameter : PublicParameter) (secretKey : SecretKey)
    (level index : ℕ) :
    simulateQ σ (treeNodeWithHash (m := OracleComp TwoHash) parameter secretKey level index) =
      treeNode queryPermutation parameter secretKey level index := by
  simp only [treeNodeWithHash, treeNode, simulateQ_buildTree, simulateQ_bind,
    simulateQ_oneTimePublicKeyWithHash, simulateQ_leafHashWithHash,
    simulateQ_tweakableHashWithHash]

theorem simulateQ_treePathWithHash (parameter : PublicParameter) (secretKey : SecretKey)
    (key : LeafIndex) :
    simulateQ σ (treePathWithHash (m := OracleComp TwoHash) parameter secretKey key) =
      treePath queryPermutation parameter secretKey key := by
  simp only [treePathWithHash, treePath, simulateQ_sequenceFin, simulateQ_treeNodeWithHash]

theorem simulateQ_deriveSignerKey (secretKey : SecretKey) :
    simulateQ σ (deriveSignerKey (m := OracleComp TwoHash) secretKey) = (do
      let (parameter, prfKey) ← deriveKeys queryPermutation secretKey
      let root ← treeNode queryPermutation parameter secretKey logLifetime 0
      return (⟨secretKey, parameter, prfKey, root⟩ : SignerKey)) := by
  simp only [deriveSignerKey, simulateQ_bind, simulateQ_pure, simulateQ_deriveKeysWithHash,
    simulateQ_treeNodeWithHash]

theorem simulateQ_signWithHash (key : SignerKey) (index : LeafIndex) (message : Message) :
    simulateQ σ (signWithHash (m := OracleComp TwoHash) key index message) =
      signWithKeys queryPermutation key.secretKey key.parameter key.prfKey key.root index
        message := by
  simp only [signWithHash, signWithKeys, simulateQ_bind, simulateQ_otsSignWithHash]
  congr 1; funext signed
  rcases signed with _ | ⟨randomness, values⟩
  · simp
  · simp only [simulateQ_bind, simulateQ_pure, simulateQ_treePathWithHash]

end KeyGenerationAndSigning

namespace RandomPermutationModel

open Common.TwoHash

/-- The two-hash scheme with the statement's secret key, both hashes over `π`. -/
noncomputable abbrev schemeOverPermutation :=
  schemeWithHashFromSeed.overPermutation digestBytesEquivBitVec ShakeRead.bytes shakeOutputOf

/-- The two-hash scheme's key generation over `π` is the statement's of the fields, beside the
secret key. -/
theorem overPermutation_generateKeys (secretKey : SecretKey) :
    schemeOverPermutation.generateKeys secretKey =
      (·, secretKey) <$> KeyGenerationAndSigning.keygenFields queryPermutation secretKey := by
  simp only [schemeOverPermutation, schemeWithHashFromSeed, Common.TwoHash.KeptKey.scheme, keptKey,
    SchemeWithTwoHashes.overPermutation]
  rw [simulateQ_bind, KeyGenerationAndSigning.simulateQ_deriveSignerKey]
  simp only [KeyGenerationAndSigning.keygenFields, keygenRest, bind_assoc, pure_bind,
    map_bind, simulateQ_pure, map_pure]

/-- The two-hash scheme's signer over `π` is the statement's signer of the fields. -/
theorem overPermutation_sign (secretKey : SecretKey) (request : SigningRequest) :
    schemeOverPermutation.sign secretKey request =
      KeyGenerationAndSigning.signFields queryPermutation secretKey request.leafIndex
        request.message := by
  simp only [schemeOverPermutation, schemeWithHashFromSeed, Common.TwoHash.KeptKey.scheme, keptKey,
    SchemeWithTwoHashes.overPermutation, simulateQ_bind,
    KeyGenerationAndSigning.simulateQ_deriveSignerKey, KeyGenerationAndSigning.signFields,
    bind_assoc, pure_bind, schemeWithHash, KeyGenerationAndSigning.simulateQ_signWithHash]

/-- The two-hash scheme's verifier over `π` is the statement's verifier of the fields. -/
theorem overPermutation_verify (publicKey : PublicKeyFields) (forgery : ForgeryFields) :
    schemeOverPermutation.verify publicKey forgery =
      Verification.verifyFields queryPermutation publicKey forgery.message forgery.signature := by
  simp only [schemeOverPermutation, schemeWithHashFromSeed, Common.TwoHash.KeptKey.scheme,
    SchemeWithTwoHashes.overPermutation, schemeWithHash, Verification.simulateQ_verifyWithHash]

end RandomPermutationModel

end LeanXmss

end
