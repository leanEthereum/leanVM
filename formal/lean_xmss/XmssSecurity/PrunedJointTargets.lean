module

public import XmssSecurity.PrunedOracle
public import XmssSecurity.PrunedKeySchedule
import all XmssSecurity.Proof.PackedStructural

/-! # Structural collisions across packed ranges in a shared hash cache -/

public section
namespace LeanXmss.Pruned
open HashSig VerifierWitness OracleComp OracleSpec Common
open scoped ENNReal

variable {ι : Type} (p : ι → PublicParameter)
    (allow : ι → StructuralSite → HashInput → Prop) (target : ι → StructuralSite → Digest)

/-- A physical query incurs one unit if it is eligible for any key and site. -/
noncomputable def familySiteFee : (unifSpec + HashSpec).Domain → Nat
  | .inl _ => 0
  | .inr x => by classical exact if ∃ i s, AtSite (p i) s x ∧ allow i s x then 1 else 0

private theorem parameter_eq_of_site {x : HashInput} {s t : StructuralSite} {a b : PublicParameter}
    (hs : AtSite a s x) (ht : AtSite b t x) : a = b := by
  obtain ⟨u,_,rfl⟩ := hs
  obtain ⟨v,_,eq⟩ := ht
  exact Classical.byContradiction fun ne => thInput_ne_of_parameter_ne ne _ _ u v eq

private theorem family_match_step (distinct : Function.Injective p) (c : HashSpec.QueryCache)
    (clean : ¬∃ i, SiteMatch (p i) (allow i) (target i) c) (t : (unifSpec + HashSpec).Domain) :
    Pr{let z ← (HashSpec.romImpl t).run c}[∃ i, SiteMatch (p i) (allow i) (target i) z.2] ≤
      (familySiteFee p allow t : ℝ≥0∞)/2^144 := by
  classical
  cases t with
  | inl n =>
    change Pr{let z ← (fun w => (w,c)) <$> (liftM (unifSpec.query n) : ProbComp _)}[_] ≤ _
    simp [clean]
  | inr x =>
    rw [romImpl_inr_run]
    cases hc : c x with
    | some w => rw [roStep_of_some hc]; simp [clean]
    | none =>
      rw [roStep_of_none hc,bind_pure_comp,prEvent_map]
      by_cases live : ∃ i s, AtSite (p i) s x ∧ allow i s x
      · obtain ⟨i,s,loc,eligible⟩ := live
        simp only [familySiteFee,ite_eq_left (show ∃ j t, AtSite (p j) t x ∧ allow j t x from ⟨i,s,loc,eligible⟩),Nat.cast_one]
        refine (prEvent_mono _ _ _ ?_).trans (fresh_structural_rate (p i) x (target i))
        rintro w ⟨j,found⟩
        obtain ⟨t,addr,_,eq⟩ := site_update (fun h => clean ⟨j,h⟩) found
        cases distinct (parameter_eq_of_site addr loc)
        exact ⟨t,addr,eq⟩
      · have miss (w : HashOutput) : ¬ ∃ i, SiteMatch (p i) (allow i) (target i) (c.cacheQuery x w) := by
          rintro ⟨j,found⟩
          obtain ⟨t,addr,ok,_⟩ := site_update (fun h => clean ⟨j,h⟩) found
          exact live ⟨j,t,addr,ok⟩
        simp [miss]

/-- Fixed, pairwise distinct public parameters permit a single adaptive query budget
across all structural sites of all keys. The cache and reference targets may be fixed
by a preceding setup, provided the initial cache contains no eligible match. -/
theorem pr_family_site_match_le {α : Type} (distinct : Function.Injective p)
    (caller : OracleComp (unifSpec + HashSpec) α) (c : HashSpec.QueryCache) (n : Nat)
    (clean : ¬∃ i, SiteMatch (p i) (allow i) (target i) c)
    (budget : QueryCostAtMost caller (familySiteFee p allow) n) :
    Pr{let z ← (simulateQ HashSpec.romImpl caller).run c}[∃ i, SiteMatch (p i) (allow i) (target i) z.2] ≤
      (n : ℝ≥0∞)/2^144 := by
  induction caller using OracleComp.inductionOn generalizing n c with
  | pure v => simp [clean]
  | query_bind t k ih =>
    obtain ⟨enough,tail⟩ := (isWeightBound_query_bind_iff ..).mp budget
    rw [simulateQ_bind,simulateQ_spec_query,StateT.run_bind]
    refine (prEvent_bind_le_prEvent_add _ _ (fun z => ∃ i, SiteMatch (p i) (allow i) (target i) z.2) _
      (ε := ((n-familySiteFee p allow t : Nat) : ℝ≥0∞)/2^144)
      (fun z hz => ih z.1 z.2 _ hz (tail z.1))).trans ?_
    refine (add_le_add (family_match_step p allow target distinct c clean t) le_rfl).trans_eq ?_
    rw [← ENNReal.add_div,← Nat.cast_add,Nat.add_sub_of_le enough]

section
open Common.TwoHash

/-- Derive the public parameters and PRF keys for distinct fixed ranges with the
real SHAKE labels in the two-oracle model. A collision between parameters or a
match in a subsequent shared structural search costs one unit per pair of ranges
plus one unit per eligible query across the entire family. The reference targets
and search strategy may both depend on all derived key material. -/
theorem pr_derived_family_site_match_le {α : Type} (sk : SecretKey) (rs : List LeafRange)
    (d : ShakeCache) (distinct : rs.Nodup)
    (fresh : ∀ r ∈ rs, d (rangeKeyInput sk r.first r.last) = none)
    (policy : (ks : List (PublicParameter × List UInt8)) →
      Fin (ks.map Prod.fst).length → StructuralSite → HashInput → Prop)
    (targets : (ks : List (PublicParameter × List UInt8)) →
      Fin (ks.map Prod.fst).length → StructuralSite → Digest)
    (caller : List (PublicParameter × List UInt8) → OracleComp (unifSpec + HashSpec) α) (n : Nat)
    (budget : ∀ ks, QueryCostAtMost (caller ks) (familySiteFee (ks.map Prod.fst).get (policy ks)) n) :
    Pr{let z ← (do
      let ks ← (simulateQ (RoSpec HashOutput ShakeOutput).romImpl
        (simulateQ (hashW cut) (rs.mapM (fun r => rangeKeys r sk)))).run' (QueryCache.addEquiv _ _ (∅,d))
      let (_,c) ← (simulateQ HashSpec.romImpl (caller ks)).run ∅
      return (ks,c) : ProbComp _)}[
        ¬(z.1.map Prod.fst).Nodup ∨ ∃ i, SiteMatch ((z.1.map Prod.fst).get i)
          (policy z.1 i) (targets z.1 i) z.2] ≤ ((rs.length.choose 2 + n : Nat) : ℝ≥0∞)/2^144 := by
  classical
  refine (prEvent_bind_le_prEvent_add _ _ (fun ks => ¬(ks.map Prod.fst).Nodup) _
    (ε := (n : ℝ≥0∞)/2^144) ?_).trans ?_
  · intro ks good
    have unique := Classical.not_not.mp good
    simp only [bind_pure_comp,prEvent_map,unique,not_true_eq_false,false_or]
    apply pr_family_site_match_le _ _ _ unique.injective_get
    · rintro ⟨i,x,s,w,_,_,cached,_⟩
      simp at cached
    · exact budget ks
  · rw [Nat.cast_add,ENNReal.add_div]
    exact add_le_add (pr_range_parameter_collision_le sk rs ∅ d distinct fresh) le_rfl

end

end LeanXmss.Pruned
end
