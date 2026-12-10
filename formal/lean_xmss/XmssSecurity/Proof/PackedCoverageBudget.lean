module

public import XmssSecurity.Proof.PackedDisclosedCache
import all XmssSecurity.Proof.PackedProbeMean
import all XmssSecurity.Proof.PackedTranscriptRisk
import all XmssSecurity.Proof.PackedContactBound
import all XmssSecurity.Proof.PackedAdaptiveDigest
import all XmssSecurity.Proof.PackedSigningTransition
import all XmssSecurity.Proof.PackedOccupancy
import all XmssSecurity.Proof.PackedAllocation
import all XmssSecurity.Proof.DisclosureGame

/-! # Accepted message words under a budget of direct queries -/

public section
namespace XmssSecurity.Bridge.PackedAccounting
open OracleComp OracleSpec Common PackedSelection LeanXmss.ProgrammedChains
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

private noncomputable abbrev stateRun {α : Type} (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (ctx : SigningContext)
    (x : OracleComp TranscriptCalls α) (st : DisclosureState) (c : HashSpec.QueryCache) :=
  backed (simulateQ (atTable u) ((simulateQ (disclosureOracle p ends high ctx) x).run st)) c

attribute [local irreducible] disclosureSign maskedHash

private theorem uncovered_step (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext) (t : TranscriptCalls.Domain)
    (st : DisclosureState) (c : HashSpec.QueryCache) (ok : Covered p ctx.root st.depths c) :
    Pr{let z ← backed (simulateQ (atTable u) ((disclosureOracle p ends high ctx t).run st)) c}[
      ¬ Covered p ctx.root z.1.2.depths z.2] ≤ rate * (fee t : Nat) := by
  rcases t with (coin | x) | req
  · change Pr{let z ← backed (simulateQ _ ((fun v => (v,st)) <$> (liftM (DisclosureSpec.query (.inl (.inl coin)))))) c}[_] ≤ _
    simp only [backed,simulateQ_map,StateT.run_map,prEvent_map,simulateQ_spec_query]
    change Pr{let z ← (fun v => (v,c)) <$> (liftM (unifSpec.query coin) : ProbComp _)}[¬ Covered p ctx.root st.depths z.2] ≤ _
    rw [prEvent_map,prEvent_eq_zero_of_forall_mem_support _ _ (fun _ _ => not_not_intro ok)]
    exact bot_le
  · change Pr{let z ← backed (simulateQ (atTable u) ((fun v => (v,st)) <$> maskedHash p ends high st.depths x)) c}[_] ≤ _
    simp only [backed,simulateQ_map,StateT.run_map,prEvent_map]
    simpa only [fee,Nat.cast_one,mul_one,rate,backed] using pr_uncovered_hash p ctx.root u ends high st.depths x c ok
  · change Pr{let z ← backed (simulateQ (atTable u) ((fun v : Option Signature × Depths =>
      (v.1,DisclosureState.mk v.2 (st.log ++ [⟨req,v.1⟩]))) <$> disclosureSign p ctx.root ends req.leafIndex
        req.message (ctx.bases req.leafIndex req.message) signingAttemptLimit 0 (ctx.path req.leafIndex) st.depths)) c}[_] ≤ _
    simp only [backed,simulateQ_map,StateT.run_map,prEvent_map]
    rw [prEvent_eq_zero_of_forall_mem_support _ _ (fun z hz =>
      not_not_intro (covered_sign p u ends ctx req st.depths c ok z hz))]
    exact bot_le

/-- An adaptive program spending at most `q` direct queries has probability at most
`q` times the acceptance fraction of leaving a covered cache uncovered. -/
private theorem uncovered_run {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext) (x : OracleComp TranscriptCalls α)
    (n : Nat) (cost : QueryCostAtMost x fee n) (st : DisclosureState) (c : HashSpec.QueryCache)
    (ok : Covered p ctx.root st.depths c) :
    Pr{let z ← stateRun p u ends high ctx x st c}[¬ Covered p ctx.root z.1.2.depths z.2] ≤ rate * n := by
  classical
  induction x using OracleComp.inductionOn generalizing n st c with
  | pure v =>
    simp only [stateRun,backed,simulateQ_pure,StateT.run_pure]
    rw [prEvent_eq_zero_of_forall_mem_support _ _ (by intro z hz; rw [support_pure,Set.mem_singleton_iff] at hz; subst z; exact not_not_intro ok)]
    exact bot_le
  | query_bind t k ih =>
    obtain ⟨room,tail⟩ := (isWeightBound_query_bind_iff ..).mp cost
    simp only [stateRun,backed,simulateQ_spec_query,StateT.run_bind,simulateQ_bind]
    let step := backed (simulateQ (atTable u) ((disclosureOracle p ends high ctx t).run st)) c
    apply (step_tail step (fun z => stateRun p u ends high ctx (k z.1.1) z.1.2 z.2)
      (fun z => ¬ Covered p ctx.root z.1.2.depths z.2) _ _ (fun _ => rate * (n-fee t : Nat))
      (uncovered_step p u ends high ctx t st c ok)
      (fun z _ safe => ih z.1.1 _ (tail z.1.1) z.1.2 z.2 (not_not.mp safe))).trans
    refine (add_le_add le_rfl (mean_le_const _ _ _ (fun _ => le_rfl))).trans_eq ?_
    rw [← mul_add,← Nat.cast_add, Nat.add_sub_of_le room]

end XmssSecurity.Bridge.PackedAccounting
end
