module

public import Common.CostCombinators
public import Common.TwoHash.CostCombinators
public import Statement.LeanXmss
import Common.Codec
import Common.WithHash

@[expose] public section

/-!
# leanXMSS's worst-case permutation calls

Bounds on every path (`QueryCostAtMost`, in calls of `π`) of the statement's leanXMSS over `π`:
key generation (`keygenFields_cost`), the signer of one request, its randomizer grinding at
the cap of `2^32` trials included (`signFields_cost`), and the verifier (`verifyFields_cost`). Every
tweakable hash hashes at most `40 + 2304` bytes, so makes at most `18` calls (`th_cost`); a SHAKE256
derivation of `P || SK.prf` makes one, of a one-time key's chain starts ten. The bounds are crude, and only serve to keep the whole game's calls below `2^128`
(`Common.SufCma.stronglyUnforgeable_of_romBoundAdv`).
-/

open OracleComp OracleSpec
open HashSig HashSig.OverPermutation

namespace Common.XmssCost

-- Elaborating a combinator's bound at a literal size otherwise unfolds the combinator.
attribute [local irreducible] sequenceFin walkChain foldPath buildTree

open LeanXmss

/-- The permutation calls of a tweakable hash. -/
def thCost : ℕ := 18

theorem hasherInput_length (parameter : PublicParameter) (address payload : HashInput)
    (haddress : address.length = 22) :
    (hasherInput parameter address payload).length = 40 + payload.length := by
  simp [hasherInput, littleEndianBytes, haddress]
  omega

theorem hashDomainAddress_length (domain : HashDomain) : (hashDomainAddress domain).length = 22 := by
  cases domain <;> simp [hashDomainAddress, address, bigEndian]

/-- An input at a verification hash domain has a 40-byte prefix. -/
theorem hashDomainInput_length (p : PublicParameter) (d : HashDomain) (payload : HashInput) :
    (hasherInput p (hashDomainAddress d) payload).length = 40 + payload.length :=
  hasherInput_length _ _ _ (hashDomainAddress_length d)

theorem th_cost (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput)
    (h : payload.length ≤ 2304) :
    QueryCostAtMost (th queryPermutation parameter (hashDomainAddress domain) payload)
      permutationCallCost thCost := by
  unfold th
  exact ((keccakHash_cost_le _ (k := 17)
    (by rw [hasherInput_length _ _ _ (hashDomainAddress_length domain)]; omega)).bind fun _ ↦
    isWeightBound_pure _ _ 0).mono (by simp [thCost])

/-! ## The verifier -/

namespace Verification

open LeanXmss.Verification

theorem chainWalk_cost (parameter : PublicParameter) (key : LeafIndex) (chainIndex : ChainIndex)
    (start steps : ℕ) (v : Digest) :
    QueryCostAtMost (chainWalk queryPermutation parameter key chainIndex start steps v)
      permutationCallCost (steps * thCost) :=
  walkChain_cost _ thCost (fun _ _ ↦ th_cost _ _ _ (by simp [littleEndianBytes])) start steps v

theorem recoverChain_cost (parameter : PublicParameter) (key : LeafIndex) (chainIndex : ChainIndex)
    (digit : WinternitzDigit) (v : Digest) :
    QueryCostAtMost (recoverChain queryPermutation parameter key chainIndex digit v)
      permutationCallCost (3 * thCost) :=
  (chainWalk_cost _ _ _ _ _ _).mono (Nat.mul_le_mul_right _ (by simp [chainLength, winternitzBits]))

theorem leafHash_cost (parameter : PublicParameter) (key : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    QueryCostAtMost (leafHash queryPermutation parameter key endpoints) permutationCallCost
      thCost :=
  th_cost _ _ _ (by rw [digestsPayload_length]; simp [chainCount])

theorem digestInput_length (randomizer : Randomizer) (parameter : PublicParameter) (root : Digest)
    (message : Message) (key : LeafIndex) :
    (digestInput randomizer parameter root message key).length = 122 := by
  simp [digestInput, framedMessage, context, littleEndianBytes, bigEndian]

theorem messageDigest_cost (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomizer : Randomizer) :
    QueryCostAtMost (messageDigest queryPermutation parameter root key message randomizer)
      permutationCallCost thCost := by
  unfold messageDigest
  exact ((keccakHash_cost_le _ (k := 1) (by rw [digestInput_length]; omega)).bind fun _ ↦
    isWeightBound_pure _ _ 0).mono (by simp [thCost])

/-- The calls of a one-time leaf's recovery. -/
def otsLeafCost : ℕ := thCost + chainCount * (3 * thCost) + thCost

theorem otsLeaf_cost (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomizer : Randomizer) (values : ChainIndex → Digest) :
    QueryCostAtMost (otsLeaf queryPermutation parameter root key message randomizer values)
      permutationCallCost otsLeafCost := by
  unfold otsLeaf
  refine ((messageDigest_cost parameter root key message randomizer).bind fun digest ↦ ?_).mono
    (Q := thCost + (chainCount * (3 * thCost) + thCost)) (by simp [otsLeafCost]; omega)
  split
  · exact ((sequenceFin_cost _ _ fun i ↦ recoverChain_cost _ _ _ _ _).bind fun endpoints ↦
      (leafHash_cost _ _ _).bind fun _ ↦ isWeightBound_pure _ _ 0).mono (by simp)
  · exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)

theorem treeFold_cost (parameter : PublicParameter) (key : LeafIndex)
    (path : Fin logLifetime → Digest) (levels : ℕ) (v : Digest) :
    QueryCostAtMost (treeFold queryPermutation parameter key path levels v)
      permutationCallCost (levels * thCost) :=
  foldPath_cost _ thCost (fun _ _ _ _ ↦ th_cost _ _ _ (by simp [nodePayload, littleEndianBytes]))
    _ _ levels v

/-- The verifier's calls. -/
def verifyCost : ℕ := otsLeafCost + logLifetime * thCost

theorem verifyFields_cost (publicKey : PublicKeyFields) (message : Message)
    (signature : SignatureFields) :
    QueryCostAtMost (verifyFields queryPermutation publicKey message signature) permutationCallCost
      verifyCost := by
  unfold verifyFields
  refine ((otsLeaf_cost _ _ _ _ _ _).bind fun leaf ↦ ?_).mono
    (Q := otsLeafCost + logLifetime * thCost) le_rfl
  cases leaf with
  | none => exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)
  | some _ =>
    exact (QueryCostAtMost.bind (treeFold_cost _ _ _ _ _) fun _ ↦ isWeightBound_pure _ _ 0).mono
      (by simp)

end Verification

/-! ## Key generation and the signer -/

namespace KeyGenerationAndSigning

open LeanXmss.Verification LeanXmss.KeyGenerationAndSigning
open LeanXmss.KeyGenerationAndSigning (shake256_map_congr)

theorem deriveKeys_cost (secretKey : SecretKey) :
    QueryCostAtMost (deriveKeys queryPermutation secretKey) permutationCallCost 1 := by
  unfold deriveKeys
  refine ((Common.TwoHash.shake256_cost _ _).bind fun _ ↦ isWeightBound_pure _ _ 0).mono ?_
  simp [keysTag, keygenDomainAddress, address, bigEndian]

/-- Splitting a SHAKE key read at byte 18 gives the public parameter and PRF key. -/
theorem split_key_read (input : List UInt8) :
    (do
      let bytes ← shake256 queryPermutation input (18 + 32)
      pure (ofLittleEndianBytes 18 (bytes.take 18), bytes.drop 18)) =
      (fun bytes : List UInt8 ↦ (ofLittleEndianBytes 18 (bytes.take 18),
        (bytes.take (18 + 32)).drop 18)) <$>
      shake256 queryPermutation input (18 + 32) := by
  simp only [bind_pure_comp]
  apply shake256_map_congr
  intro b hb
  rw [List.take_of_length_le hb.le]

/-- `deriveKeys` with `SK.prf` read from the first `18 + 32` bytes, which every output has. -/
theorem deriveKeys_eq (secretKey : SecretKey) :
    deriveKeys queryPermutation secretKey =
      (fun bytes : List UInt8 ↦ (ofLittleEndianBytes 18 (bytes.take 18),
        (bytes.take (18 + 32)).drop 18)) <$>
        shake256 queryPermutation (keysTag ++ keygenDomainAddress .keys ++
          secretKey.bytes.toList) (18 + 32) :=
  split_key_read _

/-- The calls of a one-time key's secrets: one SHAKE256 call of `72` bytes, read to `1296`. -/
def otsSecretsCost : ℕ := 10

theorem otsSecrets_cost (parameter : PublicParameter) (key : LeafIndex) (secretKey : SecretKey) :
    QueryCostAtMost (otsSecrets queryPermutation parameter key secretKey) permutationCallCost
      otsSecretsCost := by
  unfold otsSecrets
  refine ((Common.TwoHash.shake256_cost _ _).bind fun _ ↦ isWeightBound_pure _ _ 0).mono ?_
  rw [hasherInput_length _ _ _ (by simp [keygenDomainAddress, address, bigEndian])]
  simp [otsSecretsCost, chainCount]

/-- The calls of a one-time public key. -/
def oneTimePublicKeyCost : ℕ := otsSecretsCost + chainCount * (3 * thCost)

theorem oneTimePublicKey_cost (parameter : PublicParameter) (key : LeafIndex)
    (secretKey : SecretKey) :
    QueryCostAtMost (oneTimePublicKey queryPermutation parameter key secretKey)
      permutationCallCost oneTimePublicKeyCost := by
  unfold oneTimePublicKey
  exact (otsSecrets_cost _ _ _).bind fun _ ↦ sequenceFin_cost _ _ fun _ ↦
    (Verification.chainWalk_cost _ _ _ _ _ _).mono
      (Nat.mul_le_mul_right _ (by simp [chainLength, winternitzBits]))

/-- The calls of opening a one-time key once its digest is found. -/
def openCost : ℕ := otsSecretsCost + chainCount * (3 * thCost)

theorem otsSignFrom_cost (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (secretKey : SecretKey) (message : Message) (randomizerBase : Randomizer) :
    ∀ attempts trial, QueryCostAtMost
      (otsSignFrom queryPermutation parameter root key secretKey message randomizerBase attempts
        trial)
      permutationCallCost (attempts * thCost + openCost)
  | 0, _ => by
    rw [otsSignFrom_zero]
    exact isWeightBound_pure _ _ _
  | attempts + 1, trial => by
    rw [otsSignFrom_succ]
    refine ((Verification.messageDigest_cost parameter root key message _).bind
      fun digest ↦ ?_).mono (Q := thCost + (attempts * thCost + openCost)) (by
        rw [Nat.succ_mul]; omega)
    split
    next encoding _ =>
      refine (QueryCostAtMost.bind (otsSecrets_cost _ _ _) fun _ ↦
        QueryCostAtMost.bind (sequenceFin_cost (3 * thCost) _ fun i ↦ ?_) fun _ ↦
          isWeightBound_pure _ _ 0).mono (by simp [openCost])
      · refine (Verification.chainWalk_cost _ _ _ _ _ _).mono (Nat.mul_le_mul_right _ ?_)
        have := (encoding i).isLt
        simp only [chainLength, winternitzBits] at this
        omega
    · exact otsSignFrom_cost parameter root key secretKey message randomizerBase attempts
        (trial + 1)

/-- `R0`'s input has `118` bytes when `SK.prf` has `32`: one call. -/
theorem randomizerBaseOf_cost (prfKey : List UInt8) (parameter : PublicParameter)
    (message : Message) (key : LeafIndex) (h : prfKey.length ≤ 32) :
    QueryCostAtMost (randomizerBaseOf queryPermutation prfKey parameter message key)
      permutationCallCost 1 := by
  unfold randomizerBaseOf
  refine ((keccakHash_cost_le _ (k := 0) ?_).bind fun _ ↦ isWeightBound_pure _ _ 0).mono le_rfl
  simp [littleEndianBytes, framedMessage, context, bigEndian]
  omega

/-- The calls of a one-time signature: the randomizer base, the grinding at its cap, the opening. -/
def otsSignCost : ℕ := 1 + (randomizerAttemptLimit * thCost + openCost)

theorem otsSign_cost (parameter : PublicParameter) (prfKey : List UInt8) (root : Digest)
    (key : LeafIndex) (secretKey : SecretKey) (message : Message)
    (h : prfKey.length ≤ 32) :
    QueryCostAtMost (otsSign queryPermutation parameter prfKey root key secretKey message)
      permutationCallCost otsSignCost := by
  unfold otsSign
  exact (randomizerBaseOf_cost _ _ _ _ h).bind fun _ ↦ otsSignFrom_cost _ _ _ _ _ _ _ _

/-- The calls of a tree node at level `32` or below, crudely. -/
def treeNodeCost : ℕ := 2 ^ logLifetime * (oneTimePublicKeyCost + thCost) +
  (2 ^ logLifetime - 1) * thCost

theorem treeNode_cost (parameter : PublicParameter) (secretKey : SecretKey)
    (level index : ℕ) (hl : level ≤ logLifetime) :
    QueryCostAtMost (treeNode queryPermutation parameter secretKey level index)
      permutationCallCost treeNodeCost := by
  unfold treeNode
  refine (buildTree_cost _ _ (oneTimePublicKeyCost + thCost) thCost
    (fun _ ↦ (oneTimePublicKey_cost _ _ _).bind fun _ ↦ Verification.leafHash_cost _ _ _)
    (fun _ _ _ _ ↦ th_cost _ _ _ (by simp [nodePayload, littleEndianBytes])) level index).mono ?_
  have hp : 2 ^ level ≤ 2 ^ logLifetime := Nat.pow_le_pow_right (by norm_num) hl
  unfold treeNodeCost
  gcongr

/-- The calls of an authentication path. -/
def treePathCost : ℕ := logLifetime * treeNodeCost

theorem treePath_cost (parameter : PublicParameter) (secretKey : SecretKey) (key : LeafIndex) :
    QueryCostAtMost (treePath queryPermutation parameter secretKey key) permutationCallCost
      treePathCost :=
  sequenceFin_cost _ _ fun level ↦ treeNode_cost _ _ _ _ level.isLt.le

/-- Key generation's calls. -/
def keygenCost : ℕ := 1 + treeNodeCost

theorem keygenFields_cost (secretKey : SecretKey) :
    QueryCostAtMost (keygenFields queryPermutation secretKey) permutationCallCost keygenCost := by
  unfold keygenFields
  exact (QueryCostAtMost.bind (deriveKeys_cost secretKey) fun _ ↦
    QueryCostAtMost.bind (treeNode_cost _ _ _ _ le_rfl) fun _ ↦ isWeightBound_pure _ _ 0).mono
      (by simp [keygenCost])

/-- A signing request's calls: `P` and `SK.prf`, the root, the one-time signature and the path. -/
def signCost : ℕ := 1 + (treeNodeCost + (otsSignCost + treePathCost))

theorem signFields_cost (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message) :
    QueryCostAtMost (signFields queryPermutation secretKey leafIndex message) permutationCallCost
      signCost := by
  unfold signFields
  rw [deriveKeys_eq, bind_map_left]
  have hbody : ∀ bytes : List UInt8, QueryCostAtMost (do
      let root ← treeNode queryPermutation (ofLittleEndianBytes 18 (bytes.take 18)) secretKey
        logLifetime 0
      signWithKeys queryPermutation secretKey (ofLittleEndianBytes 18 (bytes.take 18))
        ((bytes.take (18 + 32)).drop 18) root leafIndex message)
      permutationCallCost (treeNodeCost + (otsSignCost + treePathCost)) := by
    intro bytes
    refine (treeNode_cost _ _ _ _ le_rfl).bind fun root ↦ ?_
    unfold signWithKeys
    refine ((otsSign_cost _ _ _ _ _ _ (by
      simp only [List.length_drop, List.length_take]; omega)).bind fun o ↦ ?_).mono
      (Q := otsSignCost + treePathCost) le_rfl
    rcases o with _ | ⟨_, _⟩
    · exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)
    · exact (QueryCostAtMost.bind (treePath_cost _ _ _) fun _ ↦ isWeightBound_pure _ _ 0).mono
        (by simp)
  exact ((Common.TwoHash.shake256_cost _ _).bind hbody).mono
    (by simp [signCost, keysTag, keygenDomainAddress, address, bigEndian])

end KeyGenerationAndSigning

open KeyGenerationAndSigning Verification

/-- **leanXMSS's total**: key generation, `2^32` signing requests and the verification stay below
`2^128` permutation calls. -/
theorem total_le : keygenCost + lifetime * signCost + verifyCost ≤ 2 ^ 128 := by
  simp only [keygenCost, signCost, otsSignCost, treePathCost, treeNodeCost,
    oneTimePublicKeyCost, otsSecretsCost, openCost, verifyCost, otsLeafCost, thCost,
    lifetime, logLifetime, chainCount, randomizerAttemptLimit]
  norm_num

end Common.XmssCost
