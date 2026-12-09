module

public import XmssSecurity.Proof.SetupCache
import all XmssSecurity.Proof.SigningDisclosure
import all XmssSecurity.Proof.ProgrammedChains
import all XmssSecurity.Proof.StructuralCollision
import Common.SequenceFin

/-!
# Signing preserves the structural collision invariant

Randomizer trials have the message header, independently of their number.
Each authentication sibling is recomputed from the existing setup cache.
-/

public section
namespace LeanXmss.VerifierWitness
open HashSig HashSig.OverPermutation OracleComp OracleSpec Common Common.SufCma
open ProgrammedChains DerivationTable Verification
open scoped ENNReal

private theorem sequence_cached {α : Type} {n : Nat} (x : Fin n → OracleComp HashSpec α)
    (c : HashSpec.QueryCache) (v : Fin n → α)
    (run : ∀ i, (simulateQ HashSpec.romImpl (liftM (x i) : OracleComp World α)).run c = pure (v i,c)) :
    (simulateQ HashSpec.romImpl (liftM (sequenceFin x) : OracleComp World _)).run c = pure (v,c) := by
  induction n with
  | zero =>
    have eq := Subsingleton.elim (fun i : Fin 0 ↦ i.elim0 : Fin 0 → α) v
    simp [sequenceFin,eq]
  | succ n ih =>
    rw [sequenceFin_succ,liftM_bind,simulateQ_bind,StateT.run_bind,run 0,pure_bind]
    simp only [liftM_bind,simulateQ_bind,StateT.run_bind]
    rw [ih (fun i ↦ x i.succ) (fun i ↦ v i.succ) (fun i ↦ run i.succ),pure_bind]
    simp only [liftM_pure,simulateQ_pure,StateT.run_pure]
    congr 2
    funext i
    cases i using Fin.cases <;> rfl

/-- The complete authentication path at any leaf can be recomputed after
setup without changing the cache, even after arbitrary intervening calls. -/
theorem rerun_auth_path (p : PublicParameter) (ends : Ends) (root : Digest) (setup c : HashSpec.QueryCache)
    (run : (root,setup) ∈ support ((simulateQ HashSpec.romImpl
      (liftM (endpointTree p ends logLifetime 0) : OracleComp World Digest)).run ∅))
    (sub : setup ≤ c) (k : LeafIndex) :
    let subtree := fun i : Fin logLifetime ↦ endpointTree p ends i.val ((k.val / 2^i.val) ^^^ 1)
    (simulateQ HashSpec.romImpl (liftM (sequenceFin subtree) : OracleComp World _)).run c =
      pure ((fun i ↦ simulateQ (completed setup) (subtree i)),c) := by
  intro subtree
  apply sequence_cached
  intro i
  apply rerun_subtree p ends root setup c run sub i.val _ i.isLt.le
  apply Nat.xor_lt_two_pow
  · apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← pow_add,Nat.sub_add_cancel i.isLt.le]
    exact k.isLt
  · exact Nat.one_lt_two_pow (by have := i.isLt; omega)

/-- A search has zero cost for a fee that vanishes on every candidate input. -/
theorem search_cost_zero (p : PublicParameter) (fee : HashInput → Nat) (k : LeafIndex)
    (m : Message) (free : ∀ r, fee (messageInput p k m r) = 0) (base : Randomizer) (n j : Nat) :
    QueryCostAtMost (spec := HashSpec) (KeyGenerationAndSigning.searchRandomizers (fun r ↦
      Codeword.decode <$> (messageDigestWithHash p k m r : OracleComp HashSpec Digest)) base n j)
      fee 0 := by
  induction n generalizing j with
  | zero => trivial
  | succ n ih =>
    rw [KeyGenerationAndSigning.searchRandomizers]
    apply (isWeightBound_map _ ?_).bind (b := 0)
    · rintro (_ | d)
      · apply ih
      · trivial
    · let r := base + BitVec.ofNat 144 j
      let x := messageInput p k m r
      have one := isWeightBound_query (spec := HashSpec) fee x
      rw [free r] at one
      exact one.bind fun _ ↦ isWeightBound_pure _ _ 0

private theorem search_zero (p : PublicParameter) (honest : StructuralSite → HashInput) (k : LeafIndex)
    (m : Message) (base : Randomizer) (n j : Nat) :
    QueryCostAtMost (spec := HashSpec) (KeyGenerationAndSigning.searchRandomizers (fun r ↦
      Codeword.decode <$> (messageDigestWithHash p k m r : OracleComp HashSpec Digest)) base n j)
      (fun x ↦ collisionFee p honest (.inr x)) 0 := by
  apply search_cost_zero
  intro r
  apply ite_eq_right
  rintro ⟨s,loc,_⟩
  exact atSite_ne_message_header loc k (RandomizerSelection.header_input p k m r)

/-- Every honest signing response preserves absence of a collision against any
fixed structural reference table when the setup cache is present. -/
theorem signing_preserves_clean (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (bases : LeafIndex → Message → Randomizer) (root : Digest) (setup c : HashSpec.QueryCache)
    (hk : (root,setup) ∈ support ((simulateQ HashSpec.romImpl
      (liftM (endpointTree p ends logLifetime 0) : OracleComp World Digest)).run ∅))
    (sub : setup ≤ c) (req : SigningRequest) (depth : Depths) (honest : StructuralSite → HashInput)
    (target : StructuralSite → Digest) (clean : ¬ CacheHit p honest target c)
    (z : (Option Signature × Depths) × HashSpec.QueryCache)
    (run : z ∈ support ((simulateQ HashSpec.romImpl (simulateQ (atTable u)
      (disclosureSign p ends bases req depth))).run c)) : ¬ CacheHit p honest target z.2 := by
  have mapped : (z.1.1,z.2) ∈ support ((simulateQ HashSpec.romImpl
      (Prod.fst <$> simulateQ (atTable u) (disclosureSign p ends bases req depth))).run c) := by
    rw [simulateQ_map,StateT.run_map,support_map]
    exact ⟨z,run,rfl⟩
  rw [disclosureSign_reply,signFromOpenings_data,simulateQ_map,simulateQ_map,StateT.run_map,support_map] at mapped
  obtain ⟨⟨data,final⟩,hd,eq⟩ := mapped
  have same := congrArg Prod.snd eq
  change final = z.2 at same
  rw [← same]
  let k := req.leafIndex
  let trials := KeyGenerationAndSigning.searchRandomizers (fun r ↦ Codeword.decode <$>
    (messageDigestWithHash p k req.message r : OracleComp HashSpec Digest)) (bases k req.message) randomizerAttemptLimit 0
  change (data,final) ∈ support ((simulateQ HashSpec.romImpl
    (liftM (signingData p ends bases req) : OracleComp World _)).run c) at hd
  rw [signingData,liftM_bind,simulateQ_bind,StateT.run_bind,mem_support_bind_iff] at hd
  obtain ⟨⟨result,after⟩,search,rest⟩ := hd
  change (result,after) ∈ support ((simulateQ HashSpec.romImpl (liftM trials : OracleComp World _)).run c) at search
  have budget : QueryCostAtMost (liftM trials : OracleComp World _) (collisionFee p honest) 0 :=
    isWeightBound_simulateQ (fun t ↦ hq t) _ _ (fun t ↦ isWeightBound_query (spec := World) _ (.inr t))
      (search_zero p honest k req.message _ _ _)
  have bound := pr_structural_cache_hit_le p honest target (liftM trials) c 0 clean budget
  have nohit : ¬ CacheHit p honest target after := by
    intro hit
    have positive := (prEvent_pos_iff _ (fun y ↦ CacheHit p honest target y.2)).mpr ⟨(result,after),search,hit⟩
    exact (not_lt_of_ge (by simpa using bound)) positive
  obtain _ | ⟨r,d⟩ := result
  · have eq : (data,final) = (none,after) := by simpa using rest
    rwa [show final = after from congrArg Prod.snd eq]
  · have inc := le_of_mem_support_run _ _ search
    rw [liftM_bind,simulateQ_bind,StateT.run_bind,rerun_auth_path p ends root setup after hk (sub.trans inc) k,
      pure_bind] at rest
    simp only [liftM_pure,simulateQ_pure,StateT.run_pure,support_pure,Set.mem_singleton_iff] at rest
    rwa [show final = after from congrArg Prod.snd rest]

end LeanXmss.VerifierWitness
end
