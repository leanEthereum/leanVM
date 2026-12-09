module

public import Common.CostCombinators
public import Statement.LeanXmss
import Common.Codec

@[expose] public section

/-!
# leanXMSS's worst-case permutation calls

Bounds on every path (`QueryCostAtMost`, in calls of `π`) of the statement's leanXMSS over `π`:
key generation (`keygenFields_cost`), the signer of one request, its randomizer grinding at
the cap of `2^32` trials included (`signFields_cost`), and the verifier (`verifyFields_cost`). Every
tweakable hash hashes at most `48 + 2304` bytes, so makes at most `18` calls (`th_cost`); the bounds
are crude, and only serve to keep the whole game's calls below `2^128`
(`Common.SufCma.stronglyUnforgeable_of_romBoundAdv`).
-/

open OracleComp OracleSpec
open HashSig (HashInput HashOutput Message chainLength winternitzBits littleEndianBytes)
open HashSig.OverPermutation (sequenceFin walkChain foldPathWith buildTreeWith keccakHash)

namespace Common.XmssCost

-- Elaborating a combinator's bound at a literal size otherwise unfolds the combinator.
attribute [local irreducible] sequenceFin walkChain foldPathWith buildTreeWith

open LeanXmss
open HashSig (WinternitzDigit)

/-- The permutation calls of a tweakable hash. -/
def thCost : ℕ := 18

theorem thInput_length (parameter : PublicParameter) (fields : TweakFields) (payload : HashInput) :
    (thInput parameter fields payload).length = 48 + payload.length := by
  simp [thInput, paddedDigest, addressBytes, littleEndianBytes]
  omega

theorem th_cost (parameter : PublicParameter) (fields : TweakFields) (payload : HashInput)
    (h : payload.length ≤ 2304) :
    QueryCostAtMost (th queryPermutation parameter fields payload) permutationCallCost thCost := by
  unfold th
  exact ((keccakHash_cost_le _ (k := 17) (by rw [thInput_length]; omega)).bind fun _ ↦
    isWeightBound_pure _ _ 0).mono (by simp [thCost])

theorem schemeSeedOf_cost (secretKey : SecretKey) :
    QueryCostAtMost (schemeSeedOf queryPermutation secretKey) permutationCallCost 1 :=
  keccakHash_cost_le _ (k := 0) (by simp [seedTag])

/-! ## The verifier -/

namespace Verification

open LeanXmss.Verification

theorem chainWalk_cost (parameter : PublicParameter) (key : LeafIndex) (chainIndex : ChainIndex)
    (start steps : ℕ) (v : Digest) :
    QueryCostAtMost (chainWalk queryPermutation parameter key chainIndex start steps v)
      permutationCallCost (steps * thCost) :=
  walkChain_cost _ thCost (fun _ _ ↦ th_cost _ _ _ (by
    simp [chainPayload, paddedDigest, littleEndianBytes])) start steps v

theorem recoverChain_cost (parameter : PublicParameter) (key : LeafIndex) (chainIndex : ChainIndex)
    (digit : WinternitzDigit) (v : Digest) :
    QueryCostAtMost (recoverChain queryPermutation parameter key chainIndex digit v)
      permutationCallCost (3 * thCost) :=
  (chainWalk_cost _ _ _ _ _ _).mono (Nat.mul_le_mul_right _ (by simp [chainLength, winternitzBits]))

theorem leafHash_cost (parameter : PublicParameter) (key : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    QueryCostAtMost (leafHash queryPermutation parameter key endpoints) permutationCallCost
      thCost :=
  th_cost _ _ _ (by simp [List.length_flatMap, paddedDigest, littleEndianBytes]; change (List.ofFn (fun _ : Fin 72 ↦ 32)).sum ≤ 2304; decide)

theorem messageDigest_cost (parameter : PublicParameter) (key : LeafIndex) (message : Message)
    (randomizer : Randomizer) :
    QueryCostAtMost (messageDigest queryPermutation parameter key message randomizer)
      permutationCallCost thCost :=
  th_cost _ _ _ (by simp [paddedDigest, littleEndianBytes])

/-- The calls of a one-time leaf's recovery. -/
def otsLeafCost : ℕ := thCost + chainCount * (3 * thCost) + thCost

theorem otsLeaf_cost (parameter : PublicParameter) (key : LeafIndex) (message : Message)
    (randomizer : Randomizer) (values : ChainIndex → Digest) :
    QueryCostAtMost (otsLeaf queryPermutation parameter key message randomizer values)
      permutationCallCost otsLeafCost := by
  unfold otsLeaf
  refine ((messageDigest_cost parameter key message randomizer).bind fun digest ↦ ?_).mono
    (Q := thCost + (chainCount * (3 * thCost) + thCost)) (by simp [otsLeafCost]; omega)
  split
  · exact ((sequenceFin_cost (3 * thCost) (n := chainCount) _ fun i ↦ recoverChain_cost _ _ _ _ _).bind fun endpoints ↦
      (leafHash_cost _ _ _).bind fun _ ↦ isWeightBound_pure _ _ 0).mono (by simp)
  · exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)

theorem treeFold_cost (parameter : PublicParameter) (key : LeafIndex)
    (path : Fin logLifetime → Digest) (levels : ℕ) (v : Digest) :
    QueryCostAtMost (treeFold queryPermutation parameter key path levels v)
      permutationCallCost (levels * thCost) :=
  foldPathWith_cost LeanXmss.nodePayload _ thCost (fun _ _ _ _ ↦ th_cost _ _ _ (by simp [LeanXmss.nodePayload, paddedDigest, littleEndianBytes]))
    _ _ levels v

/-- The verifier's calls. -/
def verifyCost : ℕ := otsLeafCost + logLifetime * thCost

theorem verifyFields_cost (publicKey : PublicKeyFields) (message : Message)
    (signature : SignatureFields) :
    QueryCostAtMost (verifyFields queryPermutation publicKey message signature) permutationCallCost
      verifyCost := by
  unfold verifyFields
  refine ((otsLeaf_cost _ _ _ _ _).bind fun leaf ↦ ?_).mono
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

/-- The calls of a one-time key's secrets. -/
def otsSecretsCost : ℕ := chainCount * thCost

theorem otsSecrets_cost (parameter : PublicParameter) (key : LeafIndex) (seed : HashOutput) :
    QueryCostAtMost (otsSecrets queryPermutation parameter key seed) permutationCallCost
      otsSecretsCost := by
  unfold otsSecrets
  exact sequenceFin_cost _ _ fun _ ↦ th_cost _ _ _ (by simp [littleEndianBytes])

/-- The calls of a one-time public key. -/
def oneTimePublicKeyCost : ℕ := otsSecretsCost + chainCount * (3 * thCost)

theorem oneTimePublicKey_cost (parameter : PublicParameter) (key : LeafIndex) (seed : HashOutput) :
    QueryCostAtMost (oneTimePublicKey queryPermutation parameter key seed)
      permutationCallCost oneTimePublicKeyCost := by
  unfold oneTimePublicKey
  exact (otsSecrets_cost _ _ _).bind fun _ ↦ sequenceFin_cost _ _ fun _ ↦
    (Verification.chainWalk_cost _ _ _ _ _ _).mono
      (Nat.mul_le_mul_right _ (by simp [chainLength, winternitzBits]))

/-- The calls of opening a one-time key once its digest is found. -/
def openCost : ℕ := otsSecretsCost + chainCount * (3 * thCost)

private theorem search_cost (p : PublicParameter) (k : LeafIndex) (m : Message) (r : Randomizer) :
    ∀ n t, QueryCostAtMost (searchRandomizers (fun x ↦ Codeword.decode <$> messageDigest queryPermutation p k m x)
      r n t) permutationCallCost (n * thCost)
  | 0, _ => trivial
  | n+1, t => by
    rw [searchRandomizers, Nat.succ_mul, Nat.add_comm (n*thCost) thCost]
    apply (isWeightBound_map _ (Verification.messageDigest_cost p k m _)).bind
    intro v
    cases v with
    | none => exact search_cost p k m r n (t+1)
    | some => trivial

theorem otsSignFrom_cost (parameter : PublicParameter) (key : LeafIndex) (seed : HashOutput)
    (message : Message) (randomizerBase : Randomizer) (attempts trial : Nat) :
    QueryCostAtMost (otsSignFrom queryPermutation parameter key seed message randomizerBase attempts trial)
      permutationCallCost (attempts * thCost + openCost) := by
  unfold otsSignFrom
  apply (search_cost ..).bind
  intro opt
  rcases opt with _ | ⟨r, digits⟩
  · trivial
  · unfold openCost
    apply (otsSecrets_cost ..).bind (b := chainCount * (3 * thCost))
    intro vs
    apply QueryCostAtMost.bind (a := chainCount * (3*thCost)) (b := 0)
    · apply sequenceFin_cost (3*thCost)
      intro i
      exact (Verification.chainWalk_cost ..).mono (Nat.mul_le_mul_right thCost (Nat.le_of_lt_succ (digits i).isLt))
    · intro vs; trivial

/-- The calls of a one-time signature: the randomizer base, the grinding at its cap, the opening. -/
def otsSignCost : ℕ := thCost + (randomizerAttemptLimit * thCost + openCost)

theorem otsSign_cost (parameter : PublicParameter) (key : LeafIndex) (seed : HashOutput)
    (message : Message) :
    QueryCostAtMost (otsSign queryPermutation parameter key seed message)
      permutationCallCost otsSignCost := by
  unfold otsSign
  exact (th_cost _ _ _ (by simp [littleEndianBytes])).bind fun _ ↦
    otsSignFrom_cost _ _ _ _ _ _ _

/-- The calls of a tree node at level `32` or below, crudely. -/
def treeNodeCost : ℕ := 2 ^ logLifetime * (oneTimePublicKeyCost + thCost) +
  (2 ^ logLifetime - 1) * thCost

theorem treeNode_cost (parameter : PublicParameter) (seed : HashOutput)
    (level index : ℕ) (hl : level ≤ logLifetime) :
    QueryCostAtMost (treeNode queryPermutation parameter seed level index)
      permutationCallCost treeNodeCost := by
  unfold treeNode
  refine (buildTreeWith_cost LeanXmss.nodePayload _ _ (oneTimePublicKeyCost + thCost) thCost
    (fun _ ↦ (oneTimePublicKey_cost _ _ _).bind fun _ ↦ Verification.leafHash_cost _ _ _)
    (fun _ _ _ _ ↦ th_cost _ _ _ (by simp [LeanXmss.nodePayload, paddedDigest, littleEndianBytes])) level index).mono ?_
  have hp : 2 ^ level ≤ 2 ^ logLifetime := Nat.pow_le_pow_right (by norm_num) hl
  unfold treeNodeCost
  gcongr

/-- The calls of an authentication path. -/
def treePathCost : ℕ := logLifetime * treeNodeCost

theorem treePath_cost (parameter : PublicParameter) (seed : HashOutput) (key : LeafIndex) :
    QueryCostAtMost (treePath queryPermutation parameter seed key) permutationCallCost
      treePathCost :=
  sequenceFin_cost _ _ fun level ↦ treeNode_cost _ _ _ _ level.isLt.le

/-- Key generation's calls. -/
def keygenCost : ℕ := 1 + (thCost + treeNodeCost)

theorem keygenFields_cost (secretKey : SecretKey) :
    QueryCostAtMost (keygenFields queryPermutation secretKey) permutationCallCost keygenCost := by
  unfold keygenFields publicParameterOf
  exact (QueryCostAtMost.bind (schemeSeedOf_cost secretKey) fun _ ↦
    QueryCostAtMost.bind (th_cost _ _ _ (by simp [littleEndianBytes])) fun _ ↦
    QueryCostAtMost.bind (treeNode_cost _ _ _ _ le_rfl) fun _ ↦ isWeightBound_pure _ _ 0).mono
      (by simp [keygenCost])

/-- A signing request's calls. -/
def signCost : ℕ := 1 + (thCost + (otsSignCost + treePathCost))

theorem signFields_cost (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message) :
    QueryCostAtMost (signFields queryPermutation secretKey leafIndex message) permutationCallCost
      signCost := by
  unfold signFields signWithSchemeSeed publicParameterOf
  refine (schemeSeedOf_cost _).bind fun seed ↦ ?_
  refine (th_cost _ _ _ (by simp [littleEndianBytes])).bind fun parameter ↦ ?_
  refine ((otsSign_cost _ _ _ _).bind fun o ↦ ?_).mono (Q := otsSignCost + treePathCost) le_rfl
  rcases o with _ | ⟨_, _⟩
  · exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)
  · exact (QueryCostAtMost.bind (treePath_cost _ _ _) fun _ ↦ isWeightBound_pure _ _ 0).mono
      (by simp)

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
