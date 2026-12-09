module

public import XmssSecurity.Proof.SignerCache
import all XmssSecurity.Proof.StructuralCollision
import all XmssSecurity.Proof.FirstChainContact
import all XmssSecurity.Proof.CleanReplay
import all XmssSecurity.Proof.VerifiedQueries

/-!
# Structural collision probability on the observed forgery transcript

Condition on the actual key-generation result. The setup cache is clean and
all reference values are fixed. Honest signing preserves that invariant. Only
the adversary's non-message queries and the verifier's structural queries can
introduce a new colliding entry.
-/

public section
namespace LeanXmss.VerifierWitness
open HashSig HashSig.OverPermutation OracleComp OracleSpec Common Common.SufCma
open ProgrammedChains DerivationTable Verification
open scoped ENNReal

private abbrev Calls := World + (SigningRequest →ₒ Option Signature)

private theorem continue_le {α β : Type} (step : OracleComp World α) (tail : α → OracleComp World β)
    (bad : HashSpec.QueryCache → Prop) (c : HashSpec.QueryCache) (cost n : Nat) (room : cost ≤ n)
    (stepBound : Pr{let z ← (simulateQ HashSpec.romImpl step).run c}[bad z.2] ≤ (cost : ℝ≥0∞)/2^144)
    (rest : ∀ z ∈ support ((simulateQ HashSpec.romImpl step).run c), ¬ bad z.2 →
      Pr{let t ← (simulateQ HashSpec.romImpl (tail z.1)).run z.2}[bad t.2] ≤ ((n-cost : Nat) : ℝ≥0∞)/2^144) :
    Pr{let t ← (simulateQ HashSpec.romImpl (step >>= tail)).run c}[bad t.2] ≤ (n : ℝ≥0∞)/2^144 := by
  rw [simulateQ_bind,StateT.run_bind]
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun z ↦ bad z.2) _ rest).trans ?_
  refine (add_le_add stepBound le_rfl).trans_eq ?_
  rw [← ENNReal.add_div,← Nat.cast_add,Nat.add_sub_of_le room]

attribute [local irreducible] CacheHit endpointTree disclosureSign installed contactAt submitAndVerify honestInput

private theorem until_le {α β : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (root : Digest) (setup : HashSpec.QueryCache)
    (hk : (root,setup) ∈ support ((simulateQ HashSpec.romImpl
      (liftM (endpointTree p ends logLifetime 0) : OracleComp World Digest)).run ∅))
    (honest : StructuralSite → HashInput) (target : StructuralSite → Digest)
    (x : OracleComp Calls α) (finish : α → DisclosureState → Option β)
    (n : Nat) (budget : QueryCostAtMost x (directFee p 0 1) n)
    (st : DisclosureState) (c : HashSpec.QueryCache) (sub : setup ≤ c) (clean : ¬ CacheHit p honest target c) :
    Pr{let z ← (simulateQ HashSpec.romImpl (installedUntilWith none p u ends high bases true x st
      (fun v s ↦ pure (finish v s)))).run c}[CacheHit p honest target z.2] ≤ (n : ℝ≥0∞)/2^144 := by
  induction x using OracleComp.inductionOn generalizing n st c with
  | pure v =>
    change Pr{let z ← (simulateQ HashSpec.romImpl (pure (finish v st) : OracleComp World _)).run c}[_] ≤ _
    simp [clean]
  | query_bind t k ih =>
    obtain ⟨room,remaining⟩ := (isWeightBound_query_bind_iff ..).mp budget
    let cont := fun v s ↦ installedUntilWith none p u ends high bases true (k v) s (fun t st ↦ pure (finish t st))
    rcases t with (coin | x) | req
    · let step : OracleComp World (unifSpec.Range coin) := liftM (World.query (.inl coin))
      apply continue_le step (fun v ↦ cont v st) (CacheHit p honest target) c 0 n (Nat.zero_le _)
      · change Pr{let z ← (fun v ↦ (v,c)) <$> (liftM (unifSpec.query coin) : ProbComp _)}[CacheHit p honest target z.2] ≤ _
        simp [clean]
      · intro z reached safe
        exact ih z.1 _ (remaining z.1) st z.2 (sub.trans (le_of_mem_support_run _ _ reached)) safe
    · change Pr{let z ← (simulateQ HashSpec.romImpl (if _ then pure none else _)).run c}[_] ≤ _
      split
      · simp [clean]
      · let step := simulateQ (fun t ↦ hq t : QueryImpl HashSpec (OracleComp World)) (installed p u ends high x)
        apply continue_le step (fun v ↦ cont v st) (CacheHit p honest target) c (verifierFee p 0 1 x) n room
        · by_cases key : ∃ i : Position, chainInput p i.1 i.2.1 i.2.2 (u i) = x
          · obtain ⟨i,rfl⟩ := key
            dsimp only [step]
            rw [installed_hit p u ends high i,simulateQ_pure,simulateQ_pure,StateT.run_pure]
            exact (prEvent_eq_zero_of_forall_mem_support _ _ (fun z hz ↦ by
              rw [support_pure, Set.mem_singleton_iff] at hz
              rw [hz]
              exact clean)).le.trans bot_le
          · rw [show step = hq (hs := HashSpec) x by
                  dsimp only [step]; rw [installed_miss _ _ _ _ _ (not_exists.mp key)]; rfl,run_hq,← romImpl_inr_run]
            exact (step_hit p honest target c clean (.inr x)).trans
              (ENNReal.div_le_div (Nat.cast_le.mpr (collisionFee_le_verifierFee p honest x)) le_rfl)
        · intro z reached safe
          exact ih z.1 _ (remaining z.1) st z.2 (sub.trans (le_of_mem_support_run _ _ reached)) safe
    · let sign := simulateQ (atTable u) (disclosureSign p ends bases req st.depths)
      let next := fun z : Option Signature × Depths ↦ cont z.1 ⟨z.2,st.log ++ [⟨req,z.1⟩]⟩
      change Pr{let z ← (simulateQ HashSpec.romImpl (sign >>= next)).run c}[CacheHit p honest target z.2] ≤ _
      apply continue_le sign next (CacheHit p honest target) c 0 n (Nat.zero_le _)
      · rw [prEvent_eq_zero_of_forall_mem_support _ _ (signing_preserves_clean p u ends bases root setup c hk sub req
          st.depths honest target clean)]
        exact bot_le
      · intro z reached safe
        exact ih z.1.1 _ (remaining z.1.1) _ z.2 (sub.trans (le_of_mem_support_run _ _ reached)) safe

/-- The structural part of a forgery witness on a surviving observation. -/
def StructuralEvent (h : Hash) (v : Values) (f : Forgery) : Prop :=
  let s := f.signature.fields
  ∃ d, Codeword.decode (output h (messageInput v.parameter s.leafIndex f.message s.randomizer)) = some d ∧
    StructuralHit h v.parameter s d (v.chain s.leafIndex) (authPath h v s.leafIndex)

/-- At fixed installed chain data, the structural witness for the actual submitted
forgery has probability at most one digest unit per non-message call. The bound
also covers observations on which the verifier rejects. -/
theorem pr_observed_structural_le_weighted (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) (q : Nat)
    (bound : ∀ pk, QueryCostAtMost (a pk) (directFee pk.fields.parameter 0 1) q) :
    Pr{let z ← (simulateQ HashSpec.romImpl (observeClean p u ends high bases a)).run ∅}[
      ∃ f ok st, z.1 = some ((f,ok),st) ∧ StructuralEvent ((completed z.2).compose (installed p u ends high))
        (derivations p u bases) f] ≤ ((q+102 : Nat) : ℝ≥0∞)/2^144 := by
  let v := derivations p u bases
  rw [observeClean,simulateQ_bind,StateT.run_bind]
  apply prEvent_bind_le_of_forall_le_of_support
  rintro ⟨root,setup⟩ hk
  let pk := PublicKeyFields.toPublicKey ⟨root,p⟩
  let h := (completed setup).compose (installed p u ends high)
  let honest := honestInput h v
  let target := fun s ↦ output h (honest s)
  have budget := submitAndVerify_weighted a pk q 0 1 (bound pk)
  simp only [Nat.mul_one,Nat.zero_add] at budget
  have param : pk.fields.parameter = p := congrArg PublicKeyFields.parameter (PublicKeyFields.toPublicKey_fields _)
  rw [param] at budget
  refine (prEvent_mono_of_support _ _ (fun z ↦ CacheHit p honest target z.2) ?_).trans
    (until_le p u ends high bases root setup hk honest target (submitAndVerify a pk) (fun res st ↦ some (res,st))
      (q+102) budget _ setup le_rfl (setup_cache_clean p u ends high bases root setup hk))
  rintro ⟨obs,c⟩ tail ⟨f,ok,st,eq,d,dec,hit⟩
  change obs = some ((f,ok),st) at eq
  subst obs
  have whole : (some ((f,ok),st),c) ∈ support ((simulateQ HashSpec.romImpl (observeClean p u ends high bases a)).run ∅) := by
    rw [observeClean,simulateQ_bind,StateT.run_bind,mem_support_bind_iff]
    exact ⟨(root,setup),hk,tail⟩
  obtain ⟨x,s,w,reach,addr,ne,stored,matchVal⟩ :=
    structuralHit_cached_at_reachable_site p u ends high bases a f ok st c whole d dec hit
  have sub : setup ≤ c := le_of_mem_support_run _ _ tail
  obtain ⟨input,value⟩ := reference_fixed p u ends high bases root setup c hk sub s reach
  unfold CacheHit
  exact ⟨x,s,w,addr,fun eq ↦ ne (eq.trans input),stored,matchVal.trans value.symm⟩

/-- Under the public direct-query budget, the probability of a structural
witness is at most one digest unit per adversary call and 102 verifier units. -/
theorem pr_observed_structural_le (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) (q : Nat)
    (bound : ∀ pk, QueryCostAtMost (a pk) advHashCalls q) :
    Pr{let z ← (simulateQ HashSpec.romImpl (observeClean p u ends high bases a)).run ∅}[
      ∃ f ok st, z.1 = some ((f,ok),st) ∧ StructuralEvent ((completed z.2).compose (installed p u ends high))
        (derivations p u bases) f] ≤ ((q+102 : Nat) : ℝ≥0∞)/2^144 := by
  apply pr_observed_structural_le_weighted
  intro pk
  apply (bound pk).mono_weight
  rintro ((coin | x) | req)
  · exact le_rfl
  · exact verifierFee_le _ _ _ _ 1 (by decide) le_rfl
  · exact le_rfl

end LeanXmss.VerifierWitness
end
