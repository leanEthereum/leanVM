module

public import XmssSecurity.Proof.StructuralTarget
public import XmssSecurity.Proof.CleanReplay
import all XmssSecurity.Proof.StructuralTarget
import all XmssSecurity.Proof.ProgrammedChains
import Common.RomComm
public import XmssSecurity.Proof.HashVerifierCost
import all XmssSecurity.Proof.HashVerifierCost
import XmssSecurity.Proof.AdaptiveDigest

/-!
# Structural collisions in a shared lazy hash cache

Given the honest inputs and target digests, only a different input at the same
site incurs a charge. Private coins, message hashes and honest recomputations
are free. A single path budget covers all sites and cached queries.
-/

public section
namespace LeanXmss.VerifierWitness
open HashSig HashSig.OverPermutation OracleComp OracleSpec Common Common.SufCma
open ProgrammedChains DerivationTable
open scoped ENNReal

/-- A distinct input at a structural site with a cached reply matching the
designated digest for that site. -/
def CacheHit (p : PublicParameter) (honest : StructuralSite → HashInput)
    (target : StructuralSite → Digest) (c : HashSpec.QueryCache) : Prop :=
  ∃ x site w, AtSite p site x ∧ x ≠ honest site ∧ c x = some w ∧ w.extractLsb' 0 144 = target site

/-- Every installed chain key is the canonical honest preimage of its site.
This holds for every completion of the backing cache. -/
private theorem installed_key_reference (back : Hash) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (j : Position) :
    honestInput (back.compose (installed p u ends high)) (derivations p u bases) (.chain j.1 j.2.1 j.2.2) =
      chainInput p j.1 j.2.1 j.2.2 (u j) := by
  change chainInput _ _ _ _ (walk _ _ _ _ 0 j.2.2.val _) = _
  let digit : Fin 4 := ⟨j.2.2.val, Nat.lt_trans j.2.2.isLt (by decide)⟩
  have atDigit := walk_installed back p u ends high j.1 j.2.1 digit
  have lt : j.2.2.val < 3 := j.2.2.isLt
  simpa only [digit, opening, dite_eq_left lt, derivations] using congrArg (chainInput p j.1 j.2.1 j.2.2) atDigit

/-- A structural witness on a surviving verifier run gives an actual
noncanonical cache entry. Completing the cache with default answers cannot
create this collision. -/
theorem structuralHit_cached_at_reachable_site (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (a : HashAdversary)
    (f : Forgery) (ok : Bool) (st : DisclosureState) (c : HashSpec.QueryCache)
    (run : (some ((f,ok),st),c) ∈ support
      ((simulateQ HashSpec.romImpl (observeClean p u ends high bases a)).run ∅)) (d : Encoding) :
    let h := (completed c).compose (installed p u ends high)
    let v := derivations p u bases
    let sig := f.signature.fields
    Codeword.decode (output h (messageInput p sig.leafIndex f.message sig.randomizer)) = some d →
    StructuralHit h p sig d (v.chain sig.leafIndex) (authPath h v sig.leafIndex) →
    ∃ x s w, ReachableSite s ∧ AtSite p s x ∧ x ≠ honestInput h v s ∧ c x = some w ∧
      w.extractLsb' 0 144 = output h (honestInput h v s) := by
  intro h v sig dec hit
  obtain ⟨⟨root,param⟩,paramEq,stored⟩ := verifier_reads_cached p u ends high bases a f ok st c run
  change param = p at paramEq
  subst param
  obtain ⟨x,s,reach,site,collided,read⟩ := structuralHit_has_reachable_target h v root f.message sig d dec hit
  have ordinary (j : Position) : chainInput p j.1 j.2.1 j.2.2 (u j) ≠ x := by
    intro eq
    have key := installed_key_reference (completed c) p u ends high bases j
    have loc := honestInput_atSite h v (.chain j.1 j.2.1 j.2.2)
    rw [key,eq] at loc
    obtain rfl := structuralSite_unique site loc
    exact collided.1 (eq.symm.trans key.symm)
  have reply : h x = completed c x := by
    change simulateQ (completed c) (installed p u ends high x) = _
    rw [installed_miss p u ends high x ordinary]
    exact simulateQ_HasQuery_query ..
  refine ⟨x,s,completed c x,reach,site,collided.1,stored x read ordinary,?_⟩
  rw [← reply]
  exact collided.2

/-- A structural witness on a surviving verifier run gives an actual
noncanonical cache entry. Completing the cache with default answers cannot
create this collision. -/
theorem structuralHit_cached (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (a : HashAdversary)
    (f : Forgery) (ok : Bool) (st : DisclosureState) (c : HashSpec.QueryCache)
    (run : (some ((f,ok),st),c) ∈ support
      ((simulateQ HashSpec.romImpl (observeClean p u ends high bases a)).run ∅)) (d : Encoding) :
    let h := (completed c).compose (installed p u ends high)
    let v := derivations p u bases
    let sig := f.signature.fields
    Codeword.decode (output h (messageInput p sig.leafIndex f.message sig.randomizer)) = some d →
    StructuralHit h p sig d (v.chain sig.leafIndex) (authPath h v sig.leafIndex) →
    CacheHit p (honestInput h v) (fun s ↦ output h (honestInput h v s)) c := by
  intro h v sig dec hit
  obtain ⟨x,s,w,_,atSite,ne,stored,value⟩ :=
    structuralHit_cached_at_reachable_site p u ends high bases a f ok st c run d dec hit
  exact ⟨x,s,w,atSite,ne,stored,value⟩

/-- Charge only a query to a structural site on a non-honest input. -/
noncomputable def collisionFee (p : PublicParameter) (honest : StructuralSite → HashInput) :
    World.Domain → Nat
  | .inl _ => 0
  | .inr x => by classical exact if ∃ site, AtSite p site x ∧ x ≠ honest site then 1 else 0

theorem collisionFee_honest (p : PublicParameter) (honest : StructuralSite → HashInput)
    (a : StructuralSite) (addr : AtSite p a (honest a)) : collisionFee p honest (.inr (honest a)) = 0 := by
  classical
  apply ite_eq_right
  rintro ⟨b,atB,ne⟩
  exact ne (congrArg honest (structuralSite_unique addr atB))

/-- Structural charges use only the non-message portion of the verifier budget.
Every canonical recomputation is free, including at a shared Merkle parent. -/
theorem collisionFee_le_verifierFee (p : PublicParameter) (honest : StructuralSite → HashInput)
    (x : HashInput) : collisionFee p honest (.inr x) ≤ Verification.verifierFee p 0 1 x := by
  classical
  change (if ∃ site, AtSite p site x ∧ x ≠ honest site then 1 else 0) ≤ _
  unfold Verification.verifierFee
  split
  · rename_i named
    obtain ⟨s,here,_⟩ := named
    rw [ite_eq_right (fun ⟨k,hk⟩ ↦ atSite_ne_message_header here k hk)]
  · exact Nat.zero_le _

/-- The concrete reference table gives zero charge to every honest structural input. -/
theorem collisionFee_reference (h : Hash) (v : DerivationTable.Values) (s : StructuralSite) :
    collisionFee v.parameter (honestInput h v) (.inr (honestInput h v s)) = 0 :=
  collisionFee_honest _ _ _ (honestInput_atSite h v s)

private theorem cache_update {p : PublicParameter} {honest : StructuralSite → HashInput}
    {target : StructuralSite → Digest} {c : HashSpec.QueryCache} (clean : ¬ CacheHit p honest target c)
    {x : HashInput} {w : HashOutput} (hit : CacheHit p honest target (c.cacheQuery x w)) :
    ∃ site, AtSite p site x ∧ x ≠ honest site ∧ w.extractLsb' 0 144 = target site := by
  obtain ⟨y,s,v,addr,ne,has,matchVal⟩ := hit
  by_cases same : y = x
  · subst y
    have eq : w = v := by simpa using has
    exact ⟨s,addr,ne,eq ▸ matchVal⟩
  · exact (clean ⟨y,s,v,addr,ne,by simpa [same] using has,matchVal⟩).elim

private theorem step_hit (p : PublicParameter) (honest : StructuralSite → HashInput)
    (target : StructuralSite → Digest) (c : HashSpec.QueryCache) (clean : ¬ CacheHit p honest target c)
    (t : World.Domain) :
    Pr{let z ← (HashSpec.romImpl t).run c}[CacheHit p honest target z.2] ≤
      (collisionFee p honest t : ℝ≥0∞) / 2^144 := by
  classical
  cases t with
  | inl n =>
    change Pr{let z ← (fun w ↦ (w,c)) <$> (liftM (unifSpec.query n) : ProbComp _)}[_] ≤ _
    simp [clean]
  | inr x =>
    rw [romImpl_inr_run]
    cases hx : c x with
    | some v => rw [roStep_of_some hx]; simp [clean]
    | none =>
      rw [roStep_of_none hx,bind_pure_comp,prEvent_map]
      by_cases eligible : ∃ site, AtSite p site x ∧ x ≠ honest site
      · simp only [collisionFee,ite_eq_left eligible,Nat.cast_one]
        refine (prEvent_mono _ _ _ ?_).trans (fresh_structural_rate p x target)
        intro w hit
        obtain ⟨s,loc,_,eq⟩ := cache_update clean hit
        exact ⟨s,loc,eq⟩
      · have misses (w : HashOutput) : ¬ CacheHit p honest target (c.cacheQuery x w) := by
          intro hit
          obtain ⟨s,loc,ne,_⟩ := cache_update clean hit
          exact eligible ⟨s,loc,ne⟩
        simp [misses]

/-- With fixed reference data and a clean initial cache, an adaptive caller
paying at most `n` structural fees over its whole run creates a collision with
probability at most `n/2^144`. Repeated queries share the same cache. -/
theorem pr_structural_cache_hit_le {α : Type} (p : PublicParameter) (honest : StructuralSite → HashInput)
    (target : StructuralSite → Digest) (caller : OracleComp World α) (c : HashSpec.QueryCache)
    (n : Nat) (clean : ¬ CacheHit p honest target c) (budget : QueryCostAtMost caller (collisionFee p honest) n) :
    Pr{let z ← (simulateQ HashSpec.romImpl caller).run c}[CacheHit p honest target z.2] ≤
      (n : ℝ≥0∞)/2^144 := by
  induction caller using OracleComp.inductionOn generalizing n c with
  | pure v => simp [clean]
  | query_bind t k ih =>
    obtain ⟨enough,tail⟩ := (isWeightBound_query_bind_iff ..).mp budget
    rw [simulateQ_bind,simulateQ_spec_query,StateT.run_bind]
    refine (prEvent_bind_le_prEvent_add _ _ (fun z ↦ CacheHit p honest target z.2) _
      (ε := ((n-collisionFee p honest t : Nat) : ℝ≥0∞)/2^144)
      (fun z hz ↦ ih z.1 z.2 _ hz (tail z.1))).trans ?_
    refine (add_le_add (step_hit p honest target c clean t) le_rfl).trans_eq ?_
    rw [← ENNReal.add_div,← Nat.cast_add,Nat.add_sub_of_le enough]

end LeanXmss.VerifierWitness
end
