module

public import Common.CostCombinators
public import Common.TwoHash.CostCombinators
public import Statement.LeanSphincs
import Common.Codec
import VCVio.EvalDist.List

@[expose] public section

/-!
# leanSPHINCS's worst-case permutation calls

Bounds on every path (`QueryCostAtMost`, in calls of `π`) of the statement's leanSPHINCS over `π`:
key generation (`keygen_cost`), the signer of one message, its WOTS+C counter search at the
cap of `2^32` trials per layer included (`signFields_cost`), and the verifier
(`verifyFields_cost`). Every addressed hash hashes at most `40 + 2304` bytes, so makes at most
`18` calls (`addressedHash_cost`); a SHAKE256 call of `secrets` absorbs `72` bytes and squeezes
`⌊(18 count - 1) / 136⌋` more blocks (`secrets_cost`); the bounds are crude, and only serve to keep the whole game's
calls below `2^128` (`Common.SufCma.stronglyUnforgeable_of_romBoundAdv`).
-/

open OracleComp OracleSpec
open HashSig (HashInput HashOutput Message littleEndianBytes bigEndianBytes chainLength
  winternitzBits WinternitzDigit)
open HashSig.OverPermutation (sequenceFin keccakHash)

namespace Common.SphincsCost

open Sphincs

-- Elaborating a combinator's bound at a literal size otherwise unfolds the combinator.
attribute [local irreducible] sequenceFin Sphincs.walkChain Sphincs.foldPath List.mapM List.range
  KeyGenerationAndSigning.merkleLevelsFrom KeyGenerationAndSigning.treeLevels
  KeyGenerationAndSigning.forsTreeOpen KeyGenerationAndSigning.keygenInternal
  KeyGenerationAndSigning.expandKey KeyGenerationAndSigning.signLayer
  KeyGenerationAndSigning.otsSignFrom KeyGenerationAndSigning.forsOpen
  KeyGenerationAndSigning.secrets

section Combinators

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → ℕ}

/-- `Common.walkChain_cost` for leanSPHINCS's chains (`Sphincs.walkChain`). -/
theorem sphincsWalkChain_cost {S : ℕ} (step : Fin S → Digest → OracleComp spec Digest)
    (b : ℕ) (h : ∀ t v, QueryCostAtMost (step t v) w b) :
    ∀ start steps v, QueryCostAtMost (Sphincs.walkChain step start steps v) w (steps * b)
  | _, 0, v => by
    simp only [Sphincs.walkChain]
    exact isWeightBound_pure _ _ _
  | start, steps + 1, v => by
    simp only [Sphincs.walkChain]
    refine ((sphincsWalkChain_cost step b h start steps v).bind fun prev ↦ ?_).mono
      (Q := steps * b + b) (by rw [Nat.succ_mul])
    split
    · exact h _ _
    · exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)

/-- `Common.foldPath_cost` for leanSPHINCS's paths (`Sphincs.foldPath`). -/
theorem sphincsFoldPath_cost (node : ℕ → ℕ → HashInput → OracleComp spec Digest)
    (b : ℕ) (h : ∀ l j left right, QueryCostAtMost (node l j (Sphincs.nodePayload left right)) w b)
    (leafIndex : ℕ) (sibling : ℕ → Digest) :
    ∀ levels v, QueryCostAtMost (Sphincs.foldPath node leafIndex sibling levels v) w (levels * b)
  | 0, v => by
    simp only [Sphincs.foldPath]
    exact isWeightBound_pure _ _ _
  | l + 1, v => by
    simp only [Sphincs.foldPath]
    refine ((sphincsFoldPath_cost node b h leafIndex sibling l v).bind fun _ ↦ ?_).mono
      (by rw [Nat.succ_mul])
    split
    · exact h _ _ _ _
    · exact h _ _ _ _

end Combinators

/-- A value has `18` bytes. -/
private theorem value_length (value : Digest) : (littleEndianBytes 18 value).length = 18 :=
  HashSig.length_littleEndianBytes (n := 18) value

/-- The payload of `n` hash values has `18 n` bytes. -/
private theorem digestsPayload_length {n : ℕ} (digests : Fin n → Digest) :
    (digestsPayload digests).length = 18 * n := by
  have h : digestsPayload digests = (List.ofFn fun i ↦ littleEndianBytes 18 (digests i)).flatten :=
    congrArg List.flatten List.map_ofFn
  rw [h]
  exact HashSig.length_flatten_ofFn_const _ fun _ ↦ value_length _

/-- The permutation calls of an addressed hash. -/
def thCost : ℕ := 18

theorem addressedHashInput_length (publicSeed : PublicParameter) (address : Address)
    (payload : HashInput) :
    (addressedHashInput publicSeed address payload).length = 40 + payload.length := by
  simp [addressedHashInput, Address.toBytes, littleEndianBytes, bigEndianBytes]
  omega

namespace Verification

open Sphincs.Verification

theorem addressedHash_cost (publicSeed : PublicParameter) (address : Address) (payload : HashInput)
    (h : payload.length ≤ 2304) :
    QueryCostAtMost (addressedHash queryPermutation publicSeed address payload) permutationCallCost
      thCost := by
  unfold addressedHash
  exact ((keccakHash_cost_le _ (k := 17) (by rw [addressedHashInput_length]; omega)).bind fun _ ↦
    isWeightBound_pure _ _ 0).mono (by simp [thCost])

theorem chainWalk_cost (publicSeed : PublicParameter) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) (chainIndex : ChainIndex) (start steps : ℕ) (v : Digest) :
    QueryCostAtMost (chainWalk queryPermutation publicSeed layer tree leaf chainIndex start steps v)
      permutationCallCost (steps * thCost) :=
  sphincsWalkChain_cost _ thCost (fun _ _ ↦ addressedHash_cost _ _ _ (by simp [value_length]))
    start steps v

theorem recoverChain_cost (publicSeed : PublicParameter) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) (chainIndex : ChainIndex) (digit : WinternitzDigit) (v : Digest) :
    QueryCostAtMost (recoverChain queryPermutation publicSeed layer tree leaf chainIndex digit v)
      permutationCallCost (3 * thCost) :=
  (chainWalk_cost _ _ _ _ _ _ _ _).mono
    (Nat.mul_le_mul_right _ (by simp [chainLength, winternitzBits]))

theorem leafHash_cost (publicSeed : PublicParameter) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) (endpoints : ChainIndex → Digest) :
    QueryCostAtMost (leafHash queryPermutation publicSeed layer tree leaf endpoints)
      permutationCallCost thCost :=
  addressedHash_cost _ _ _ (by rw [digestsPayload_length]; simp [chainCount])

theorem encode_cost (publicSeed : PublicParameter) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) (message : Digest) (counter : EncodingCounter) :
    QueryCostAtMost (encode queryPermutation publicSeed layer tree leaf message counter)
      permutationCallCost thCost := by
  unfold encode
  exact ((addressedHash_cost _ _ _ (by simp [value_length, bigEndianBytes])).bind fun _ ↦
    isWeightBound_pure _ _ 0).mono (by simp)

/-- The calls of a one-time leaf's recovery. -/
def otsLeafCost : ℕ := thCost + (chainCount * (3 * thCost) + thCost)

theorem otsLeaf_cost (publicSeed : PublicParameter) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) (message : Digest) (counter : EncodingCounter)
    (values : ChainIndex → Digest) :
    QueryCostAtMost (otsLeaf queryPermutation publicSeed layer tree leaf message counter values)
      permutationCallCost otsLeafCost := by
  unfold otsLeaf
  refine ((encode_cost _ _ _ _ _ _).bind fun e ↦ ?_).mono le_rfl
  cases e with
  | none => exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)
  | some _ =>
    exact (QueryCostAtMost.bind (sequenceFin_cost _ _ fun _ ↦ recoverChain_cost _ _ _ _ _ _ _)
      fun _ ↦ QueryCostAtMost.bind (leafHash_cost _ _ _ _ _) fun _ ↦ isWeightBound_pure _ _ 0).mono
        (by simp)

theorem treeFold_cost (publicSeed : PublicParameter) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) (path : ℕ → Digest) (levels : ℕ) (v : Digest) :
    QueryCostAtMost (treeFold queryPermutation publicSeed layer tree leaf path levels v)
      permutationCallCost (levels * thCost) :=
  sphincsFoldPath_cost _ thCost (fun _ _ _ _ ↦ addressedHash_cost _ _ _ (by
    simp [nodePayload, value_length])) _ _ levels v

theorem layerHeight_le (layer : Layer) : layerHeight layer ≤ 10 := by
  unfold layerHeight
  split <;> omega

/-- The calls of one FORS tree's recovery. -/
def forsTreeRecoverCost : ℕ := thCost + forsTreeHeight * thCost

theorem forsTreeRecover_cost (publicSeed : PublicParameter) (index : Index)
    (forsTree : ForsTreeIndex) (leaf : ForsLeafIndex) (opening : ForsTreeOpening) :
    QueryCostAtMost (forsTreeRecover queryPermutation publicSeed index forsTree leaf opening)
      permutationCallCost forsTreeRecoverCost := by
  unfold forsTreeRecover forsLeafHash
  exact (addressedHash_cost _ _ _ (by simp [value_length])).bind fun _ ↦
    sphincsFoldPath_cost _ thCost (fun _ _ _ _ ↦ addressedHash_cost _ _ _ (by
      simp [nodePayload, value_length])) _ _ _ _

/-- The calls of the FORS key's recovery. -/
def forsRecoverCost : ℕ := forsTreeCount * forsTreeRecoverCost + thCost

theorem forsRecover_cost (publicSeed : PublicParameter) (index : Index)
    (leaves : ForsTreeIndex → ForsLeafIndex) (opening : ForsTreeIndex → ForsTreeOpening) :
    QueryCostAtMost (forsRecover queryPermutation publicSeed index leaves opening)
      permutationCallCost forsRecoverCost := by
  unfold forsRecover forsPublicKey
  exact (sequenceFin_cost _ _ fun _ ↦ forsTreeRecover_cost _ _ _ _ _).bind fun _ ↦
    addressedHash_cost _ _ _ (by rw [digestsPayload_length]; simp [forsTreeCount])

theorem messageDigest_cost (publicKey : Sphincs.PublicKeyFields) (randomizer : Randomizer)
    (message : Message) :
    QueryCostAtMost (messageDigest queryPermutation publicKey randomizer message)
      permutationCallCost 2 := by
  unfold messageDigest messageDigestCall
  exact (QueryCostAtMost.bind (sequenceFin_cost 1 _ fun _ ↦ keccakHash_cost_le _ (k := 0)
    (by simp [messageDigestInput, framedMessage, contextString, value_length, digestCallCount]; omega)) fun _ ↦
      isWeightBound_pure _ _ 0).mono (by simp [digestCallCount])

/-- The calls of one layer of the walk up the hypertree. -/
def layerCost : ℕ := otsLeafCost + 10 * thCost

theorem verifyLayers_cost (publicSeed : PublicParameter) (index : Index)
    (signature : SignatureFields) :
    ∀ n message, QueryCostAtMost (verifyLayers queryPermutation publicSeed index signature n message)
      permutationCallCost (n * layerCost)
  | 0, _ => by
    simp only [verifyLayers]
    exact isWeightBound_pure _ _ _
  | n + 1, message => by
    simp only [verifyLayers]
    split
    · refine ((otsLeaf_cost _ _ _ _ _ _ _).bind fun v ↦ ?_).mono
        (Q := otsLeafCost + (10 * thCost + n * layerCost)) (by
          have := Nat.add_one_mul n layerCost; unfold layerCost at *; omega)
      cases v with
      | none => exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)
      | some _ =>
        refine ((treeFold_cost _ _ _ _ _ _ _).bind fun _ ↦ ?_).mono
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ (layerHeight_le _)) _)
        split
        · exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)
        · exact verifyLayers_cost publicSeed index signature n _
    · exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)

/-- The verifier's calls. -/
def verifyCost : ℕ := 2 + (forsRecoverCost + layerCount * layerCost)

theorem verifyFields_cost (publicKey : Sphincs.PublicKeyFields) (message : Message)
    (signature : SignatureFields) :
    QueryCostAtMost (verifyFields queryPermutation publicKey message signature)
      permutationCallCost verifyCost := by
  unfold verifyFields
  refine (messageDigest_cost _ _ _).bind fun _ ↦ (forsRecover_cost _ _ _ _).bind fun _ ↦ ?_
  refine ((verifyLayers_cost _ _ _ _ _).bind fun r ↦ ?_).mono (Q := layerCount * layerCost + 0)
    (by simp)
  cases r <;> exact isWeightBound_pure _ _ _

end Verification

namespace KeyGenerationAndSigning

open Sphincs.Verification Sphincs.KeyGenerationAndSigning Verification

theorem expandKey_cost (secretSeed : SecretKey) :
    QueryCostAtMost (expandKey queryPermutation secretSeed) permutationCallCost 1 := by
  unfold expandKey
  have hlen : (keyDerivationInput secretSeed).length = 72 := by
    simp [keyDerivationInput, keyDerivationPrefix, seedTag, keysAddress, makeAddress,
      Address.toBytes, bigEndianBytes]
  exact ((Common.TwoHash.shake256_cost _ _).bind fun _ ↦ isWeightBound_pure _ _ 0).mono
    (by rw [hlen])

/-- The calls of `count` secrets: one SHAKE256 call, its `72` bytes one block, then
`⌊(18 count - 1) / 136⌋` more blocks. -/
def secretsCost (count : ℕ) : ℕ := 1 + (18 * count - 1) / 136

theorem secrets_cost (key : ExpandedKey) (domain : KeygenDomain) (count : ℕ) :
    QueryCostAtMost (secrets queryPermutation key domain count) permutationCallCost
      (secretsCost count) := by
  unfold secrets
  have h := Common.TwoHash.shake256_cost (addressedHashInput key.publicSeed
    (keygenDomainFields domain) key.secretSeed.bytes.toList) (18 * count)
  rw [addressedHashInput_length, Vector.length_toList] at h
  exact (isWeightBound_map _ h).mono (by simp [secretsCost])

theorem prfMessage_cost (secretPrfKey : HashOutput) (optionalRandomness : Digest) (message : Message) :
    QueryCostAtMost (prfMessage queryPermutation secretPrfKey optionalRandomness message)
      permutationCallCost 1 := by
  unfold prfMessage
  exact ((keccakHash_cost_le _ (k := 0) (by
    simp [framedMessage, contextString, littleEndianBytes])).bind fun _ ↦
    isWeightBound_pure _ _ 0).mono le_rfl

/-- Merkle levels over at most `L` nodes make at most `L` node hashes per level. -/
theorem merkleLevelsFrom_cost (node : ℕ → ℕ → HashInput → OracleComp RandomPermutationOracles Digest)
    (b : ℕ) (hn : ∀ h j left right, QueryCostAtMost (node h j (nodePayload left right)) permutationCallCost b)
    (L : ℕ) : ∀ remaining height (below : List Digest), below.length ≤ L →
      QueryCostAtMost (merkleLevelsFrom node height below remaining) permutationCallCost
        (remaining * (L * b))
  | 0, _, _, _ => by
    simp only [merkleLevelsFrom]
    exact isWeightBound_pure _ _ _
  | remaining + 1, height, below, hb => by
    simp only [merkleLevelsFrom]
    have hlen : (List.range (below.length / 2)).length ≤ L := by
      rw [List.length_range]
      omega
    refine (QueryCostAtMost.bind_of_support ((mapM_cost _ b (fun _ ↦ hn _ _ _ _) _).mono
      (Nat.mul_le_mul_right b hlen)) fun above habove ↦ ?_).mono
      (Q := L * b + remaining * (L * b)) (by rw [Nat.add_one_mul]; omega)
    have hab : above.length ≤ L :=
      (List.length_of_mem_support_mapM _ _ above habove).trans_le hlen
    exact ((merkleLevelsFrom_cost node b hn L remaining _ above hab).bind fun _ ↦
      isWeightBound_pure _ _ 0).mono (by simp)

/-- The calls of a one-time key's secrets. -/
def otsSecretsCost : ℕ := secretsCost chainCount

theorem otsSecrets_cost (key : ExpandedKey) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) :
    QueryCostAtMost (otsSecrets queryPermutation key layer tree leaf) permutationCallCost
      otsSecretsCost :=
  secrets_cost _ _ _

/-- The calls of a one-time key's leaf. -/
def otsPublicLeafCost : ℕ := otsSecretsCost + (chainCount * (3 * thCost) + thCost)

theorem otsPublicLeaf_cost (key : ExpandedKey) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) :
    QueryCostAtMost (otsPublicLeaf queryPermutation key layer tree leaf) permutationCallCost
      otsPublicLeafCost := by
  unfold otsPublicLeaf
  exact (otsSecrets_cost _ _ _ _).bind fun _ ↦
    (sequenceFin_cost (3 * thCost) _ fun _ ↦ (chainWalk_cost _ _ _ _ _ _ _ _).mono
      (Nat.mul_le_mul_right _ (by simp [chainLength, winternitzBits]))).bind fun _ ↦
    leafHash_cost _ _ _ _ _

/-- The calls of opening a one-time key once its counter is found. -/
def openCost : ℕ := otsSecretsCost + chainCount * (3 * thCost)

theorem otsSignFrom_cost (key : ExpandedKey) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) (message : Digest) :
    ∀ attempts counter, QueryCostAtMost
      (otsSignFrom queryPermutation key layer tree leaf message attempts counter)
      permutationCallCost (attempts * thCost + openCost)
  | 0, _ => by
    simp only [otsSignFrom]
    exact isWeightBound_pure _ _ _
  | attempts + 1, counter => by
    simp only [otsSignFrom]
    refine ((encode_cost _ _ _ _ _ _).bind fun e ↦ ?_).mono
      (Q := thCost + (attempts * thCost + openCost)) (by rw [Nat.succ_mul]; omega)
    cases e with
    | some encoding =>
      refine (QueryCostAtMost.bind (otsSecrets_cost _ _ _ _) fun _ ↦
        QueryCostAtMost.bind (sequenceFin_cost (3 * thCost) _ fun i ↦ ?_) fun _ ↦
          isWeightBound_pure _ _ 0).mono (by simp [openCost])
      refine (chainWalk_cost _ _ _ _ _ _ _ _).mono (Nat.mul_le_mul_right _ ?_)
      have := (encoding i).isLt
      simp only [chainLength, winternitzBits] at this
      omega
    | none => exact otsSignFrom_cost key layer tree leaf message attempts (counter + 1)

/-- The calls of a one-time signature: the counter search at its cap, then the opening. -/
def otsSignCost : ℕ := encodingAttemptLimit * thCost + openCost

theorem otsSign_cost (key : ExpandedKey) (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex)
    (message : Digest) :
    QueryCostAtMost (otsSign queryPermutation key layer tree leaf message) permutationCallCost
      otsSignCost :=
  otsSignFrom_cost _ _ _ _ _ _ _

/-- The calls of a hypertree tree's levels, crudely at height `10`. -/
def treeLevelsCost : ℕ := 2 ^ 10 * otsPublicLeafCost + 10 * (2 ^ 10 * thCost)

theorem treeLevels_cost (key : ExpandedKey) (layer : Layer) (tree : TreeIndex) :
    QueryCostAtMost (treeLevels queryPermutation key layer tree) permutationCallCost
      treeLevelsCost := by
  unfold treeLevels merkleLevels
  have hh := layerHeight_le layer
  have hp : 2 ^ layerHeight layer ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hh
  refine (QueryCostAtMost.bind_of_support ((mapM_cost _ _ (fun _ ↦ otsPublicLeaf_cost _ _ _ _)
    _).mono (Nat.mul_le_mul_right _ (by rw [List.length_range]; exact hp))) fun leaves hl ↦ ?_).mono
    le_rfl
  have hl' : leaves.length ≤ 2 ^ 10 :=
    (List.length_of_mem_support_mapM _ _ leaves hl).trans_le (by rw [List.length_range]; exact hp)
  exact (merkleLevelsFrom_cost _ thCost (fun _ _ _ _ ↦ addressedHash_cost _ _ _ (by
    simp [nodePayload, value_length])) _ _ 0 leaves hl').mono
    (Nat.mul_le_mul_right _ hh)

/-- The calls of one FORS tree, built once. -/
def forsTreeOpenCost : ℕ := secretsCost (2 ^ forsTreeHeight) +
  (2 ^ forsTreeHeight * thCost + forsTreeHeight * (2 ^ forsTreeHeight * thCost))

theorem forsTreeOpen_cost (key : ExpandedKey) (index : Index) (forsTree : ForsTreeIndex)
    (leaf : ForsLeafIndex) :
    QueryCostAtMost (forsTreeOpen queryPermutation key index forsTree leaf) permutationCallCost
      forsTreeOpenCost := by
  unfold forsTreeOpen merkleLevels
  refine ((secrets_cost _ _ _).bind fun secrets ↦ ?_).mono
    (by simp only [forsTreeOpenCost]; exact le_rfl)
  refine (QueryCostAtMost.bind_of_support (mapM_cost _ thCost (fun _ ↦ addressedHash_cost _ _ _
    (by simp [value_length])) _) fun leaves hl ↦ ?_).mono (by rw [List.length_range])
  have hl' : leaves.length ≤ 2 ^ forsTreeHeight :=
    (List.length_of_mem_support_mapM _ _ leaves hl).trans_le (by rw [List.length_range])
  exact ((merkleLevelsFrom_cost _ thCost (fun _ _ _ _ ↦ addressedHash_cost _ _ _ (by
    simp [nodePayload, value_length])) _ _ 0 leaves hl').bind fun _ ↦
    isWeightBound_pure _ _ 0).mono (by simp)

/-- The calls of the FORS instance. -/
def forsOpenCost : ℕ := forsTreeCount * forsTreeOpenCost + thCost

theorem forsOpen_cost (key : ExpandedKey) (index : Index) (leaves : ForsTreeIndex → ForsLeafIndex) :
    QueryCostAtMost (forsOpen queryPermutation key index leaves) permutationCallCost
      forsOpenCost := by
  unfold forsOpen forsPublicKey
  exact (QueryCostAtMost.bind (sequenceFin_cost _ _ fun _ ↦ forsTreeOpen_cost _ _ _ _) fun _ ↦
    QueryCostAtMost.bind (addressedHash_cost _ _ _ (by
      rw [digestsPayload_length]; simp [forsTreeCount])) fun _ ↦ isWeightBound_pure _ _ 0).mono
    (by simp [forsOpenCost])

/-- Key generation's calls. -/
def keygenCost : ℕ := 1 + treeLevelsCost

theorem keygenInternal_cost (key : ExpandedKey) :
    QueryCostAtMost (keygenInternal queryPermutation key) permutationCallCost treeLevelsCost := by
  unfold keygenInternal
  exact ((treeLevels_cost _ _ _).bind fun _ ↦ isWeightBound_pure _ _ 0).mono (by simp)

theorem keygen_cost (secretKey : SecretKey) :
    QueryCostAtMost (keygen queryPermutation secretKey) permutationCallCost keygenCost := by
  unfold keygen
  refine (expandKey_cost _).bind fun _ ↦ ((keygenInternal_cost _).bind fun p ↦ ?_).mono
    (Q := treeLevelsCost + 0) (by simp)
  obtain ⟨_, _⟩ := p
  exact isWeightBound_pure _ _ _

/-- A layer's signature's calls. -/
def signLayerCost : ℕ := otsSignCost + treeLevelsCost

theorem signLayer_cost (key : ExpandedKey) (top : List (List Digest)) (index : Index)
    (layer : Layer) (message : Digest) :
    QueryCostAtMost (signLayer queryPermutation key top index layer message) permutationCallCost
      signLayerCost := by
  unfold signLayer
  refine ((otsSign_cost _ _ _ _ _).bind fun o ↦ ?_).mono
    (Q := otsSignCost + (treeLevelsCost + 0)) (by simp [signLayerCost])
  rcases o with _ | ⟨_, _⟩
  · exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)
  · dsimp only
    split
    · exact (QueryCostAtMost.bind (isWeightBound_pure _ _ 0) fun _ ↦ isWeightBound_pure _ _ 0).mono
        (Nat.zero_le _)
    · exact QueryCostAtMost.bind (treeLevels_cost _ _ _) fun _ ↦ isWeightBound_pure _ _ 0

/-- A signing request's calls. -/
def signCost : ℕ := 1 + (treeLevelsCost + (1 + (2 + (forsOpenCost + 3 * signLayerCost))))

theorem signFields_cost (secretKey : SecretKey) (message : Message) :
    QueryCostAtMost (signFields queryPermutation secretKey message) permutationCallCost
      signCost := by
  unfold signFields signWithExpandedKey
  refine (expandKey_cost _).bind fun _ ↦ (keygenInternal_cost _).bind fun p ↦ ?_
  obtain ⟨_, _⟩ := p
  refine (prfMessage_cost _ _ _).bind fun _ ↦ (messageDigest_cost _ _ _).bind fun _ ↦
    (forsOpen_cost _ _ _).bind fun f ↦ ?_
  obtain ⟨_, _⟩ := f
  refine ((signLayer_cost _ _ _ _ _).bind fun o ↦ ?_).mono
    (Q := signLayerCost + (signLayerCost + (signLayerCost + 0))) (by omega)
  rcases o with _ | ⟨_, _⟩
  · exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)
  refine (signLayer_cost _ _ _ _ _).bind fun o ↦ ?_
  rcases o with _ | ⟨_, _⟩
  · exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)
  refine (signLayer_cost _ _ _ _ _).bind fun o ↦ ?_
  rcases o with _ | ⟨_, _⟩ <;> exact isWeightBound_pure _ _ _

end KeyGenerationAndSigning

open KeyGenerationAndSigning Verification

/-- **leanSPHINCS's total**: key generation, `signatureLimit` signing requests and the verification
stay below `2^128` permutation calls. -/
theorem total_le : keygenCost + signatureLimit * signCost + verifyCost ≤ 2 ^ 128 := by
  simp only [keygenCost, signCost, signLayerCost, otsSignCost, treeLevelsCost, otsPublicLeafCost,
    otsSecretsCost, secretsCost, openCost, forsOpenCost, forsTreeOpenCost, verifyCost, forsRecoverCost,
    forsTreeRecoverCost, layerCost, otsLeafCost, thCost, signatureLimit, chainCount,
    encodingAttemptLimit, forsTreeCount, forsTreeHeight, layerCount]
  norm_num

end Common.SphincsCost
