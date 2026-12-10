module

public import XmssSecurity.Proof.PackedJointBudget
import all XmssSecurity.Proof.PackedRecordedBudget
import all XmssSecurity.Proof.PackedClientExpectation
import XmssSecurity.Proof.PackedDisclosedCache
public import XmssSecurity.Proof.PackedSelectionSpent
public import XmssSecurity.Proof.PackedMaskedRisk
import all XmssSecurity.Proof.PackedJointBudget
import all XmssSecurity.Proof.PackedQueryPrice
import all XmssSecurity.Proof.PackedTranscriptRisk
import all XmssSecurity.Proof.PackedAllocation
import all XmssSecurity.Proof.PackedFirstMatch
import all XmssSecurity.Proof.PackedContactBound
import XmssSecurity.Proof.PackedVerifierCost
import all XmssSecurity.Proof.PackedClient
import all XmssSecurity.Proof.PackedReplay
import all XmssSecurity.Proof.ForgeryCases

/-! # Joint expected loss over the packed randomizer table -/

public section
namespace XmssSecurity.Bridge.PackedAccounting
open OracleSpec OracleComp Common Seeded LeanXmss.ProgrammedChains LeanXmss.VerifierWitness PackedSelection
open scoped ENNReal BigOperators
set_option backward.isDefEq.respectTransparency false

private theorem client_calls (a : Adversary1) (pk : PublicKey) (q : Nat) (bound : OwnBound1 a q) :
    QueryCostAtMost (checkedClient (toModelAdversary a) pk) fee (q+103) := by
  unfold checkedClient
  apply (direct_cost a pk q bound).bind
  intro f
  apply QueryCostAtMost.bind (a := 103) (b := 0)
  · apply world_cost
    apply (isQueryBound_congr (fun _ b => show 0 < b ↔ 1 ≤ b from by omega)
      (fun _ _ => rfl)).mp
    exact total_verify ..
  · exact fun _ => isWeightBound_pure _ _ 0

private theorem client_weighted_cost (a : Adversary1) (pk : PublicKey) (q : Nat) (bound : OwnBound1 a q) :
    QueryCostAtMost (checkedClient (toModelAdversary a) pk) jointCalls (2*q+173) := by
  unfold checkedClient
  have direct := ((direct_cost a pk q bound).mul_weight 2).mono_weight (w := jointCalls) (by
    rintro ((coin | input) | request)
    · exact le_rfl
    · exact LeanXmss.Verification.packedQueryWeight_le input
    · exact le_rfl)
  apply direct.bind
  intro f
  apply QueryCostAtMost.bind (a := 173) (b := 0)
  · apply world_cost
    rw [← verify_eq]
    exact LeanXmss.Verification.verify_packed_weight (toRealPk pk) f.message (toRealSig f.leafIndex f.signature)
  · exact fun _ => isWeightBound_pure _ _ 0

/-- At fixed hidden chain values and supported setup, averaging the stopped forgery
and blind-probe losses gives both the per-hash bound and the bound using disclosed
chain depths. Both apply to the same adaptive client and final verifier. -/
theorem sum_masked_probe_le (a : Adversary1) (pk : PublicKey) (q : Nat) (bound : OwnBound1 a q)
    (small : q+103 ≤ 2^143) (u : Position → Digest) (ends : Ends) (high : Position → BitVec 112)
    (c : QueryCache HashSpec) (setup : (pk.root,c) ∈ support
      ((simulateQ randomOracle (endpointNode pk.parameter ends treeHeight Concrete.rootNode)).run ∅)) :
    let x := checkedClient (toModelAdversary a) pk
    let ctx := fun t => signingContext pk.parameter pk.root ends t c
    (∑ t : RandomizerOutputs, (Pr{let w ← maskedRunAt a pk ends high t c u}[w = true] +
      remaining pk.parameter u ends high (ctx t) x ⟨initialDepths,[]⟩ c)) ≤
      ∑ _ : RandomizerOutputs, ((2*q + min 173 (2*q+105) : Nat) : ℝ≥0∞)/2^144 := by
  intro x ctx
  classical
  let p := pk.parameter
  let st : DisclosureState := ⟨initialDepths,[]⟩
  let honest := canonicalInput (Concrete.replayHash c) p u ends
  let spent := fun t price => directSpent p u ends high (ctx t) price x st c
  let wait := fun k t => pending p u ends high (ctx t) k x st c
  let probe := fun t => remaining p u ends high (ctx t) x st c
  let direct := fun t => spent t (recordedPrice p pk.root honest)
  let prior := fun k t => spent t (beforePrice p pk.root k)
  let w : ℝ≥0∞ := 2/2^144
  have cost := client_calls a pk q bound
  have started t : Pr{let v ← maskedRunAt a pk ends high t c u}[v = true] ≤ direct t + ∑ k, wait k t :=
    (maskedRunAt_le_transcriptRisk a pk ends high t c u setup).trans
      (risk_le_direct_add_pending p u ends high (ctx t) honest x st c Finset.univ (fun k _ => Finset.mem_univ k))
  have split (k : LeafIndex) : ∑ t, wait k t ≤ ∑ t, w * prior k t :=
    pending_le_spent (⟨Vector.replicate 36 0⟩ : Message) pk u ends high c x _ small k
      (fun t => prefix_budget k p u ends high (ctx t) x st _ cost) setup
  have total : ∑ t, ∑ k, wait k t ≤ ∑ t, ∑ k, w * prior k t := by
    rw [Finset.sum_comm,Finset.sum_comm (f := fun t k => w * prior k t)]
    exact Finset.sum_le_sum fun k _ => split k
  calc
    _ ≤ ∑ t, ((direct t + ∑ k, wait k t) + probe t) :=
      Finset.sum_le_sum fun t _ => add_le_add (started t) le_rfl
    _ ≤ ∑ t, ((direct t + ∑ k, w * prior k t) + probe t) := by
      simp only [Finset.sum_add_distrib]
      exact add_le_add (add_le_add le_rfl total) le_rfl
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro t _
      rw [← Finset.mul_sum]
      change (spent t (recordedPrice p pk.root honest) + w * ∑ k, spent t (beforePrice p pk.root k)) + _ ≤ _
      rw [← direct_combine p pk.root u ends high (ctx t) honest x st c]
      have joint := joint_spent p u ends high (ctx t) honest x _ (client_weighted_cost a pk q bound) st c
      have recorded := recorded_spent p u ends high (ctx t) honest x _ (recorded_client a pk q bound) st c
      have probeBound := remaining_client a pk q bound u ends high (ctx t) rfl c st (covered_setup pk ends c setup)
      by_cases h : 173 ≤ 2*q+105
      · rw [min_eq_left h]
        exact joint
      · rw [min_eq_right (Nat.le_of_not_ge h)]
        refine (add_le_add recorded probeBound).trans ?_
        rw [← ENNReal.add_div, ← Nat.cast_add]
        exact ENNReal.div_le_div (Nat.cast_le.mpr (by omega)) le_rfl

end XmssSecurity.Bridge.PackedAccounting
end
