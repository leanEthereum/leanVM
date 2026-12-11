module

public import XmssSecurity.Proof.PackedJointBudget
import XmssSecurity.Proof.PackedSubmissionRisk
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

/-- Averaging over the signer's randomizer table converts all selection and
recorded charges of a client into charges on its own direct hash reads. -/
private theorem risk_le_spent {α : Type} (pk : PublicKey) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (c : QueryCache HashSpec) (x : OracleComp TranscriptCalls α)
    (q : Nat) (small : q ≤ 2^143) (cost : QueryCostAtMost x fee q)
    (setup : (pk.root,c) ∈ support ((simulateQ randomOracle (endpointNode pk.parameter ends treeHeight Concrete.rootNode)).run ∅)) :
    let ctx := fun t => signingContext pk.parameter pk.root ends t c
    let honest := canonicalInput (Concrete.replayHash c) pk.parameter u ends
    ∑ t, transcriptRisk pk.parameter u ends high (ctx t) honest x ⟨initialDepths,[]⟩ c ≤
      ∑ t, directSpent pk.parameter u ends high (ctx t)
        (fun log y => (rawPrice pk.parameter pk.root honest log y : ℝ≥0∞)/2^144) x ⟨initialDepths,[]⟩ c := by
  intro ctx honest
  classical
  let p := pk.parameter
  let st : DisclosureState := ⟨initialDepths,[]⟩
  let spent := fun t price => directSpent p u ends high (ctx t) price x st c
  let wait := fun k t => pending p u ends high (ctx t) k x st c
  let w : ℝ≥0∞ := 2/2^144
  calc
    _ ≤ ∑ t : RandomizerOutputs, (spent t (recordedPrice p pk.root honest) + ∑ k, wait k t) :=
      Finset.sum_le_sum fun t _ => risk_le_direct_add_pending p u ends high (ctx t) honest x st c Finset.univ
        (fun k _ => Finset.mem_univ k)
    _ ≤ ∑ t : RandomizerOutputs, (spent t (recordedPrice p pk.root honest) + ∑ k, w * spent t (beforePrice p pk.root k)) := by
      simp only [Finset.sum_add_distrib]
      apply add_le_add le_rfl
      rw [Finset.sum_comm,Finset.sum_comm (f := fun t k => w * spent t (beforePrice p pk.root k))]
      apply Finset.sum_le_sum
      exact fun k _ => pending_le_spent (⟨Vector.replicate 36 0⟩ : Message) pk u ends high c x q small k
        (fun t => prefix_budget k p u ends high (ctx t) x st q cost) setup
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.mul_sum]
      exact (direct_combine p pk.root u ends high (ctx t) honest x st c).symm

/-- Before verification, averaging the selection and recorded charges uses only the
adversary's direct-query budget. Each query allocates at most two digest units. -/
private theorem prefix_risk (a : Adversary1) (pk : PublicKey) (q : Nat) (bound : OwnBound1 a q)
    (small : q ≤ 2^143) (u : Position → Digest) (ends : Ends) (high : Position → BitVec 112)
    (c : QueryCache HashSpec) (setup : (pk.root,c) ∈ support
      ((simulateQ randomOracle (endpointNode pk.parameter ends treeHeight Concrete.rootNode)).run ∅)) :
    let x := (toModelAdversary a).main pk
    let ctx := fun t => signingContext pk.parameter pk.root ends t c
    let honest := canonicalInput (Concrete.replayHash c) pk.parameter u ends
    ∑ t : RandomizerOutputs, transcriptRisk pk.parameter u ends high (ctx t) honest x ⟨initialDepths,[]⟩ c ≤
      ∑ _ : RandomizerOutputs, ((2*q : Nat):ℝ≥0∞)/2^144 := by
  intro x ctx honest
  classical
  let p := pk.parameter
  let st : DisclosureState := ⟨initialDepths,[]⟩
  have cost := direct_cost a pk q bound
  refine (risk_le_spent pk u ends high c x q small cost setup).trans (Finset.sum_le_sum ?_)
  exact fun t _ => recorded_spent p u ends high (ctx t) honest x _ (recorded_adversary a pk q bound) st c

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
      ∑ _ : RandomizerOutputs, ((2*q + min 173 (2*q+38) : Nat) : ℝ≥0∞)/2^144 := by
  intro x ctx
  classical
  let p := pk.parameter
  let st : DisclosureState := ⟨initialDepths,[]⟩
  let honest := canonicalInput (Concrete.replayHash c) p u ends
  by_cases h : 173 ≤ 2*q+38
  · rw [min_eq_left h]
    let probe t := remaining p u ends high (ctx t) x st c
    let risk t := transcriptRisk p u ends high (ctx t) honest x st c
    let spent t := directSpent p u ends high (ctx t) (fun log y => (rawPrice p pk.root honest log y : ℝ≥0∞)/2^144) x st c
    calc
      _ ≤ ∑ t, (risk t + probe t) := Finset.sum_le_sum fun t _ =>
        add_le_add (maskedRunAt_le_transcriptRisk a pk ends high t c u setup) le_rfl
      _ ≤ ∑ t, (spent t + probe t) := by
        simp only [Finset.sum_add_distrib]
        exact add_le_add (risk_le_spent pk u ends high c x _ small (client_calls a pk q bound) setup) le_rfl
      _ ≤ _ := Finset.sum_le_sum fun t _ =>
        joint_spent p u ends high (ctx t) honest x _ (client_weighted_cost a pk q bound) st c
  · rw [min_eq_right (Nat.le_of_not_ge h)]
    let risk t := transcriptRisk p u ends high (ctx t) honest ((toModelAdversary a).main pk) st c
    have sumRisk := prefix_risk a pk q bound (by omega) u ends high c setup
    calc
      _ ≤ ∑ t : RandomizerOutputs, (37/2^144 + risk t + ((2*q+1 : Nat):ℝ≥0∞)/2^144) := by
        apply Finset.sum_le_sum
        intro t _
        exact add_le_add (maskedRunAt_le_prefix_risk a pk ends high t c u setup)
          (remaining_client a pk q bound u ends high (ctx t) rfl c st (covered_setup pk ends c setup))
      _ ≤ ∑ _ : RandomizerOutputs, (37/2^144 + ((2*q : Nat):ℝ≥0∞)/2^144 + ((2*q+1 : Nat):ℝ≥0∞)/2^144) := by
        simp only [Finset.sum_add_distrib]
        exact add_le_add (add_le_add le_rfl sumRisk) le_rfl
      _ = _ := by
        apply Finset.sum_congr rfl
        intro _ _
        rw [← ENNReal.add_div,← ENNReal.add_div]
        have num : (37 : ℝ≥0∞) + ((2*q : Nat):ℝ≥0∞) + ((2*q+1 : Nat):ℝ≥0∞) =
            ((2*q + (2*q+38) : Nat):ℝ≥0∞) := by push_cast; ring
        exact congrArg (fun v : ℝ≥0∞ => v / 2^144) num

end XmssSecurity.Bridge.PackedAccounting
end
