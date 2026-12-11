module

public import XmssSecurity.Proof.PackedVerifierExpectation
import all XmssSecurity.Proof.PackedVerifierExpectation
import all XmssSecurity.Proof.PackedCoverageBudget
import all XmssSecurity.Proof.PackedJointBudget
import all XmssSecurity.Proof.PackedProbeMean
import all XmssSecurity.Proof.PackedOccupancy
import all XmssSecurity.Proof.PackedContactBound
import all XmssSecurity.Proof.PackedTranscriptRisk
import all XmssSecurity.Proof.PackedClient
import all XmssSecurity.Proof.PackedAdaptiveDigest
import all XmssSecurity.Proof.PackedAllocation
import all XmssSecurity.Proof.DisclosureGame

/-! # Expected blind probes over the adaptive adversary and final verification -/

public section
namespace XmssSecurity.Bridge.PackedAccounting
open OracleComp OracleSpec Common Seeded PackedSelection LeanXmss.ProgrammedChains
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

private theorem run_forward {α : Type} (p : PublicParameter) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext) (st : DisclosureState)
    (x : OracleComp HashSpec α) :
    ((simulateQ (disclosureOracle p ends high ctx) (simulateQ forwardQuery
        (liftM x : OracleComp OracleWorld α))).run st) =
      (fun w => (w,st)) <$> simulateQ (maskedHash p ends high st.depths) x := by
  induction x using OracleComp.inductionOn with
  | pure v => simp only [liftM_pure,simulateQ_pure,StateT.run_pure,map_pure]
  | query_bind t k ih =>
    rw [liftM_bind,simulateQ_bind,simulateQ_bind,StateT.run_bind]
    have q : simulateQ forwardQuery (liftM (liftM (HashSpec.query t) : OracleComp HashSpec _)) =
        liftM (TranscriptCalls.query (.inl (.inr t))) := by
      change simulateQ forwardQuery (liftM (OracleWorld.query (.inr t))) = _
      exact simulateQ_spec_query ..
    rw [q,simulateQ_spec_query,simulateQ_query_bind]
    change (((fun w => (w,st)) <$> maskedHash p ends high st.depths t) >>= _) = _
    rw [map_bind]
    erw [bind_map_left]
    exact bind_congr ih

private theorem remaining_client (a : Adversary1) (pk : PublicKey) (q : Nat) (bound : OwnBound1 a q)
    (u : Position → Digest) (ends : Ends) (high : Position → BitVec 112) (ctx : SigningContext)
    (rootEq : ctx.root = pk.root) (c : HashSpec.QueryCache) (st : DisclosureState)
    (ok : Covered pk.parameter ctx.root st.depths c) :
    remaining pk.parameter u ends high ctx (checkedClient (toModelAdversary a) pk) st c ≤
      ((2*q+1 : Nat) : ℝ≥0∞)/2^144 := by
  let p := pk.parameter
  let adv := (toModelAdversary a).main pk
  let interaction := ((simulateQ (disclosureOracle p ends high ctx) adv).run st)
  let draw := stateRun p u ends high ctx adv st c
  have direct : QueryCostAtMost adv fee q := direct_cost a pk q bound
  have pcost : QueryCostAtMost interaction disclosureCost q :=
    isWeightBound_run_simulateQ _ _ _ (step_cost p ends high ctx)
      (direct.mono_weight (w := chainCalls p) (by
        rintro ((coin | input) | r)
        · exact le_rfl
        · exact chainFee_le ..
        · exact le_rfl)) st
  let loss := fun z : (Forgery × DisclosureState) × HashSpec.QueryCache =>
    verifierLoss pk z.1.1 u ends high z.1.2.depths z.2
  have reduced : remaining p u ends high ctx (checkedClient (toModelAdversary a) pk) st c =
      probeEval u interaction c (fun z c' => loss (z,c')) := by
    unfold remaining checkedClient
    rw [simulateQ_bind,StateT.run_bind,probe_bind]
    apply congrArg (probeEval u interaction c)
    funext z c'
    rcases z with ⟨f,st'⟩
    dsimp only
    rw [simulateQ_bind,StateT.run_bind]
    change probeEval u
      (((simulateQ (disclosureOracle p ends high ctx) (simulateQ forwardQuery
        (liftM (Concrete.verify pk f.leafIndex f.message f.signature : OracleComp HashSpec _)))).run st') >>= _)
      c' _ = _
    rw [run_forward,← verify_eq,probe_bind]
    erw [probe_map]
    rfl
  have unc := uncovered_run p u ends high ctx adv q direct st c ok
  have expected := mean_bad draw (fun z => ¬ Covered p ctx.root z.1.2.depths z.2) loss
    (1/2^144) (69/2^144)
    (fun z _ good => verifierLoss_of_covered pk z.1.1 u ends high z.1.2.depths z.2 (rootEq ▸ not_not.mp good))
    (fun z _ => (verifierLoss_le pk z.1.1 u ends high z.1.2.depths z.2).trans le_add_self)
  have late : mean draw loss ≤ 1/2^144 + (q:ℝ≥0∞) * (1/2^144) := by
    apply expected.trans
    apply add_le_add le_rfl
    calc _ ≤ (rate * q) * (69/2^144) := mul_le_mul_left unc _
         _ = (q:ℝ≥0∞) * (rate * (69/2^144)) := by ac_rfl
         _ ≤ (q:ℝ≥0∞) * (1/2^144) := mul_le_mul_right rate_times_probes _
  rw [reduced]
  apply (probe_step_bound u interaction q pcost c _).trans
  refine (add_le_add le_rfl late).trans_eq ?_
  push_cast
  simp only [div_eq_mul_inv]
  ring

end XmssSecurity.Bridge.PackedAccounting
end
