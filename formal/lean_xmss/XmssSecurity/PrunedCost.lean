module

public import XmssSecurity.PrunedGame
public import Common.XmssCost
import Common.TwoHash.AdvBudget

/-! # Permutation-call budgets for range keys -/

public section

namespace LeanXmss.Pruned
open OracleComp OracleSpec Common
open HashSig HashSig.OverPermutation Verification KeyGenerationAndSigning
open Common.XmssCost Common.XmssCost.KeyGenerationAndSigning

private theorem surrogate_cost (p : PublicParameter) (sk : SecretKey) (l j : Nat) :
    QueryCostAtMost (surrogate queryPermutation p sk l j) permutationCallCost 1 := by
  unfold surrogate
  refine ((TwoHash.shake256_cost _ _).bind fun _ ↦ isWeightBound_pure _ _ 0).mono ?_
  rw [hasherInput_length _ _ _ (by simp [address, bigEndian])]
  simp

private def nodeCalls (l : Nat) : Nat :=
  2 ^ l * (oneTimePublicKeyCost + thCost) + (2 ^ l - 1) * thCost

private theorem prunedNode_cost (p : PublicParameter) (sk : SecretKey) (first last : LeafIndex)
    (l j : Nat) :
    QueryCostAtMost (prunedNode queryPermutation p sk first last l j) permutationCallCost
      (nodeCalls l) := by
  induction l generalizing j with
  | zero =>
    rw [prunedNode_zero]
    split
    · unfold leafNode
      simpa only [nodeCalls, pow_zero, one_mul, Nat.sub_self, Nat.zero_mul, Nat.add_zero] using
        (oneTimePublicKey_cost p _ sk).bind fun _ ↦ Common.XmssCost.Verification.leafHash_cost _ _ _
    · exact (surrogate_cost ..).mono (by decide)
  | succ l ih =>
    rw [prunedNode_succ]
    split
    · refine ((ih _).bind fun _ ↦ (ih _).bind fun _ ↦
        th_cost _ _ _ (by simp [nodePayload, littleEndianBytes])).mono ?_
      have pos : 0 < 2 ^ l := Nat.two_pow_pos l
      simp only [nodeCalls, pow_succ, oneTimePublicKeyCost, otsSecretsCost, chainCount, thCost]
      omega
    · apply (surrogate_cost ..).mono
      have pos : 0 < 2 ^ (l + 1) := Nat.two_pow_pos _
      simp only [nodeCalls, oneTimePublicKeyCost, otsSecretsCost, chainCount, thCost]
      omega

private theorem prunedNode_cost_le (p : PublicParameter) (sk : SecretKey) (first last : LeafIndex)
    (l j : Nat) (hl : l ≤ logLifetime) :
    QueryCostAtMost (prunedNode queryPermutation p sk first last l j) permutationCallCost
      treeNodeCost := by
  apply (prunedNode_cost ..).mono
  have hp : 2 ^ l ≤ 2 ^ logLifetime := Nat.pow_le_pow_right (by decide) hl
  unfold nodeCalls treeNodeCost
  gcongr

/-- Any inclusive range fits the full-key setup budget on every execution path. -/
theorem prunedKeygen_cost (sk : SecretKey) (first last : LeafIndex) :
    QueryCostAtMost (prunedKeygen queryPermutation sk first last) permutationCallCost
        keygenCost := by
  unfold prunedKeygen prunedKeygenFields
  apply isWeightBound_map
  rw [deriveRangeKeys, split_key_read, bind_map_left]
  refine ((TwoHash.shake256_cost _ _).bind fun _ ↦
    (prunedNode_cost_le _ _ _ _ _ _ le_rfl).bind fun _ ↦ isWeightBound_pure _ _ 0).mono ?_
  simp [keygenCost, rangeKeyInput, bigEndian, address, keygenDomainAddress]

/-- One byte-level signing request fits the full-key signing budget, including root
recomputation, authentication-path computation, and an exhausted randomizer search. -/
theorem prunedSign_cost (sk : SecretKey) (first last k : LeafIndex) (m : Message) :
    QueryCostAtMost (prunedSign queryPermutation sk first last k m) permutationCallCost
        signCost := by
  unfold prunedSign prunedSignFields
  apply isWeightBound_map
  split
  · rw [deriveRangeKeys, split_key_read, bind_map_left]
    refine ((TwoHash.shake256_cost _ _).bind fun b ↦
      (prunedNode_cost_le _ _ _ _ _ _ le_rfl).bind (b := otsSignCost +
          treePathCost) fun root ↦ ?_).mono ?_
    · unfold prunedSignWithKeys
      refine (otsSign_cost _ _ root _ _ _ (by simp)).bind fun o ↦ ?_
      rcases o with _ | ⟨_, _⟩
      · exact (isWeightBound_pure _ _ _).mono (Nat.zero_le treePathCost)
      · exact ((sequenceFin_cost treeNodeCost _ fun i ↦
          prunedNode_cost_le _ _ _ _ _ _ i.isLt.le).bind fun _ ↦ isWeightBound_pure _ _ 0).mono
            (by simp [treePathCost])
    · simp [signCost, rangeKeyInput, bigEndian, address, keygenDomainAddress]
  · exact (isWeightBound_pure _ _ _).mono (Nat.zero_le signCost)

/-- Honest work has the same budget for every terminal transcript event and every private
seed sampler. The verifier always runs on the submitted forgery. -/
theorem game_cost_for_event (r : LeafRange) (seed : ProbComp SecretKey)
    (win : QueryLog SigningOracleSpec → Forgery → Bool)
    (a : PublicKey → OracleComp (RandomPermutationOracles + SigningOracleSpec) Forgery) (q n : Nat)
    (direct : ∀ pk, QueryCostAtMost (a pk) SufCma.adversaryPermutationCost q)
    (requests : ∀ pk, QueryCostAtMost (a pk) SufCma.signingRequestCost n) :
    QueryCostAtMost (SufCma.forgeryGame
      { schemeVcv r with sampleSeed := seed, winningCondition := win } a)
      permutationCallCost (keygenCost +
          (q + signCost * n) + Common.XmssCost.Verification.verifyCost) := by
  apply TwoHash.forgeryGame_cost
  · intro sk
    exact isWeightBound_map _ (prunedKeygen_cost sk r.first r.last)
  · intro sk req
    exact prunedSign_cost sk r.first r.last req.leafIndex req.message
  · intro pk f
    exact Common.XmssCost.Verification.verifyFields_cost pk.fields f.message f.signature.fields
  · exact direct
  · exact requests

end LeanXmss.Pruned
end
