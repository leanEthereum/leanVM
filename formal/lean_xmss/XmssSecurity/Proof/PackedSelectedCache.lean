module

public import XmssSecurity.Proof.PackedCollisionWitness
public import XmssSecurity.Proof.PackedTranscriptRisk
public import VCVio.OracleComp.QueryTracking.RandomOracle.Redirect
import all XmssSecurity.Proof.PackedProbeMean
import all XmssSecurity.Proof.PackedTranscriptRisk
import all XmssSecurity.Proof.PackedRecordedHit
import all XmssSecurity.Proof.PackedStructural
import all XmssSecurity.Proof.PackedDigest
import all XmssSecurity.Proof.PackedReplay

/-! # Cache events on a selected verification chain, the leaf and the authentication path -/

public section
namespace XmssSecurity.Bridge.PackedAccounting
open OracleComp OracleSpec LeanXmss.VerifierWitness LeanXmss.ProgrammedChains Common Common.SufCma PackedSelection
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Keep all inputs except those addressed to another chain. -/
def Kept (p : PublicParameter) (i : ChainIndex) (x : HashInput) : Prop :=
  ∀ s, AtSite p s x → selectedSite i s

theorem kept_site {p : PublicParameter} {i : ChainIndex} {s : StructuralSite} {x : HashInput}
    (addr : AtSite p s x) : Kept p i x ↔ selectedSite i s :=
  ⟨fun h => h s addr, fun h _ other => structuralSite_unique addr other ▸ h⟩

private theorem kept_header {p root : PublicParameter} {k : LeafIndex} {x : HashInput}
    (known : header x = leafHeader p root k) (i : ChainIndex) : Kept p i x := by
  intro s addr
  rw [header_none_of_site addr] at known
  contradiction

noncomputable abbrev keptCache (p : PublicParameter) (i : ChainIndex) (c : HashSpec.QueryCache) :=
  @QueryCache.filter _ HashSpec (Kept p i) (Classical.decPred _) c

theorem kept_partner {p root : PublicParameter} {log : PackedLog} {c : HashSpec.QueryCache}
    (i : ChainIndex) (h : PackedSignedPartner p root log c) : PackedSignedPartner p root log (keptCache p i c) := by
  obtain ⟨r,s,mem,w,hw,d,hd,x,ne,head,v,hv,vd⟩ := h
  refine ⟨r,s,mem,w,?_,d,hd,x,ne,head,v,?_,vd⟩
  · rw [QueryCache.filter_apply, ite_eq_left (kept_header (header_input p root r.leafIndex r.message s.randomness) i)]
    exact hw
  · rw [QueryCache.filter_apply, ite_eq_left (kept_header (head.trans (header_input ..)) i)]
    exact hv

private theorem kept_registered {p root : PublicParameter} {log : PackedLog} {c : HashSpec.QueryCache}
    (i : ChainIndex) (reg : Registered p root log c) : Registered p root log (keptCache p i c) := by
  intro r s mem
  obtain ⟨w,hw,v⟩ := reg r s mem
  refine ⟨w,?_,v⟩
  rw [QueryCache.filter_apply,ite_eq_left (kept_header (header_input p root r.leafIndex r.message s.randomness) i)]
  exact hw

/-- Direct hash queries at retained inputs cost one. A private random draw costs zero. -/
noncomputable def keptFee (p : PublicParameter) (i : ChainIndex) : World.Domain → Nat
  | .inl _ => 0
  | .inr x => by classical exact if Kept p i x then 1 else 0

/-- A direct query costs one when its input passes the cache filter. -/
theorem keptFee_of_kept {p : PublicParameter} {i : ChainIndex} {x : HashInput}
    (keep : Kept p i x) : keptFee p i (.inr x) = 1 := by
  classical
  exact ite_eq_left keep

private theorem kept_step (p root : PublicParameter) (i : ChainIndex)
    (honest : StructuralSite → HashInput) (target : StructuralSite → Digest)
    (log : PackedLog) (c : HashSpec.QueryCache) (reg : Registered p root log c)
    (clean : ¬ liveHit p root honest target log (keptCache p i c)) (t : World.Domain) :
    Pr{let z ← (HashSpec.romImpl t).run c}[liveHit p root honest target log (keptCache p i z.2)] ≤
      (keptFee p i t : ℝ≥0∞) / 2^144 := by
  classical
  rcases t with coin | x
  · change Pr{let z ← (fun w ↦ (w,c)) <$> (liftM (unifSpec.query coin) : ProbComp _)}[_] ≤ _
    simp [clean]
  · rw [romImpl_inr_run]
    cases prev : c x with
    | some w => rw [roStep_of_some prev]; simp [clean]
    | none =>
      rw [roStep_of_none prev,bind_pure_comp,prEvent_map]
      by_cases keep : Kept p i x
      · have eq (w : HashOutput) :
            keptCache p i (c.cacheQuery x w) = (keptCache p i c).cacheQuery x w := by
          ext y : 1
          by_cases same : y = x
          · subst y; simp [QueryCache.filter_apply,keep]
          · simp [QueryCache.filter_apply,QueryCache.cacheQuery_of_ne _ _ same]
        have orig := hash_live_step p root honest target log (keptCache p i c)
          (kept_registered i reg) clean (.inr x)
        rw [romImpl_inr_run, roStep_of_none (by simpa [QueryCache.filter_apply, keep] using prev),
          bind_pure_comp, prEvent_map] at orig
        simp only [eq]
        apply orig.trans
        apply ENNReal.div_le_div _ le_rfl
        apply Nat.cast_le.mpr
        simp only [keptFee,ite_eq_left keep,recordedFee]
        split <;> decide
      · have eq (w : HashOutput) : keptCache p i (c.cacheQuery x w) = keptCache p i c := by
          ext y : 1
          by_cases same : y = x
          · subst y; simp [QueryCache.filter_apply,keep]
          · simp [QueryCache.filter_apply,QueryCache.cacheQuery_of_ne _ _ same]
        simp [eq,clean]

theorem kept_run_le {α : Type} (p root : PublicParameter) (i : ChainIndex) (honest : StructuralSite → HashInput)
    (target : StructuralSite → Digest) (log : PackedLog) (caller : OracleComp World α) (c : HashSpec.QueryCache)
    (reg : Registered p root log c) (clean : ¬ liveHit p root honest target log (keptCache p i c))
    (n : Nat) (cost : QueryCostAtMost caller (keptFee p i) n) :
    Pr{let z ← backed caller c}[liveHit p root honest target log (keptCache p i z.2)] ≤ (n:ℝ≥0∞)/2^144 := by
  classical
  induction caller using OracleComp.inductionOn generalizing n c with
  | pure v => simp [backed,clean]
  | query_bind t k ih =>
    obtain ⟨room,tail⟩ := (isWeightBound_query_bind_iff ..).mp cost
    rw [backed,simulateQ_bind,simulateQ_spec_query,StateT.run_bind]
    have step := kept_step p root i honest target log c reg clean t
    refine (step_tail ((HashSpec.romImpl t).run c) (fun z => backed (k z.1) z.2)
      (fun z => liveHit p root honest target log (keptCache p i z.2))
      (fun z => liveHit p root honest target log (keptCache p i z.2))
      ((keptFee p i t : ℝ≥0∞) / 2^144) (fun _ => ((n - keptFee p i t : Nat) : ℝ≥0∞) / 2^144)
      step ?_).trans ?_
    · intro z hz safe
      apply ih z.1 z.2 _ safe _ (tail z.1)
      apply registered_mono reg
      apply le_of_mem_support_run (liftM (OracleWorld.query t)) c
      simpa only [simulateQ_spec_query] using hz
    · refine (add_le_add le_rfl (mean_le_const _ _ _ (fun _ => le_rfl))).trans_eq ?_
      rw [← ENNReal.add_div,← Nat.cast_add,Nat.add_sub_of_le room]

end XmssSecurity.Bridge.PackedAccounting
end
