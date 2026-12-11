module

public import XmssSecurity.Proof.PackedFirstRequest
public import XmssSecurity.Proof.Bridge.Budget
public import XmssSecurity.Proof.PackedSetupCache
import all XmssSecurity.Proof.PackedDigest
import all XmssSecurity.Proof.PackedContactBound
import all XmssSecurity.Proof.PackedFirstRequest
import all XmssSecurity.Proof.PackedAdaptiveDigest
import all XmssSecurity.Proof.SigningDisclosure
import all XmssSecurity.Proof.PackedReplay
import all XmssSecurity.Proof.FirstChainContact
import all XmssSecurity.Proof.ConsistentQueryBound
import all Common.WithHash

/-!
# Accepted message digests at the first request across leaves

Each fresh physical query can add an accepted digest at at most one leaf. A
signing search can extend its own leaf's cache, but never the cache for a leaf
still waiting for its first request. Earlier hidden-chain contact stops the run.
-/

public section
namespace XmssSecurity.Bridge
open OracleComp OracleSpec Seeded LeanXmss.ProgrammedChains Common
open PackedSelection
open scoped BigOperators ENNReal
set_option backward.isDefEq.respectTransparency false

private noncomputable abbrev avg {α : Type} (x : ProbComp α) (f : α → ℝ≥0∞) :=
  ∑' z, Pr{let u ← x}[u = z] * f z
private noncomputable abbrev count (p root : PublicParameter) (k : LeafIndex) (c : QueryCache HashSpec) :=
  (acceptedAddresses (leafHeader p root k) c).ncard
private noncomputable def credit (p root : PublicParameter) (s : Finset LeafIndex) (c : QueryCache HashSpec) : ℝ≥0∞ :=
  ∑ k ∈ s, (count p root k c : ℝ≥0∞)
private abbrev FiniteCounts (p root : PublicParameter) (c : QueryCache HashSpec) :=
  ∀ k, (acceptedAddresses (leafHeader p root k) c).Finite

/-- Count direct packed message queries naming the fixed key's parameter and root. -/
noncomputable def messageCalls (p root : PublicParameter) : (OracleWorld + SigningSpec).Domain → Nat
  | .inl (.inr x) => by classical exact if ∃ k, header x = leafHeader p root k then 1 else 0
  | _ => 0

private theorem avg_sum {α : Type} (x : ProbComp α) (s : Finset LeafIndex) (f : LeafIndex → α → ℝ≥0∞) :
    avg x (fun z => ∑ k ∈ s, f k z) = ∑ k ∈ s, avg x (f k) := by
  induction s using Finset.induction_on with
  | empty => simp [avg]
  | insert k s outside ih =>
    simp only [Finset.sum_insert outside]
    simpa only [avg,mul_add,tsum_add] using congrArg (avg x (f k) + ·) ih

private theorem fee_sum (p root : PublicParameter) (s : Finset LeafIndex) (t : OracleWorld.Domain) :
    ∑ k ∈ s, headerCost (leafHeader p root k) t ≤ messageCalls p root (.inl t) := by
  classical
  rcases t with n|x
  · simp [headerCost,messageCalls]
  · by_cases has : ∃ k ∈ s, header x = leafHeader p root k
    · obtain ⟨k,hk,eq⟩ := has
      rw [Finset.sum_eq_single k]
      · simp [headerCost,messageCalls,eq]
      · intro j _ ne
        exact ite_eq_right (fun other => ne (by simpa [leafHeader] using other.symm.trans eq))
      · simp [hk]
    · exact (Finset.sum_eq_zero (fun k hk => ite_eq_right (fun eq => has ⟨k,hk,eq⟩))).le.trans (Nat.zero_le _)

private theorem direct_credit (p root : PublicParameter) (s : Finset LeafIndex) (t : OracleWorld.Domain)
    (c : QueryCache HashSpec) (finite : FiniteCounts p root c) :
    avg ((romImpl t).run c) (fun z => credit p root s z.2) ≤
      credit p root s c + rate * (messageCalls p root (.inl t) : Nat) := by
  unfold credit
  rw [avg_sum]
  calc
    _ ≤ ∑ k ∈ s, ((count p root k c : ℝ≥0∞) + rate * headerCost (leafHeader p root k) t) :=
      Finset.sum_le_sum fun k _ => count_step (leafHeader p root k) t c (finite k)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      apply add_le_add le_rfl
      apply mul_le_mul_right
      exact_mod_cast fee_sum p root s t

private theorem free_credit {α : Type} (p root : PublicParameter) (s : Finset LeafIndex)
    (act : OracleComp OracleWorld α) (c : QueryCache HashSpec) (finite : FiniteCounts p root c)
    (zero : ∀ k ∈ s, QueryCostAtMost act (headerCost (leafHeader p root k)) 0) :
    avg ((simulateQ romImpl act).run c) (fun z => credit p root s z.2) ≤ credit p root s c := by
  unfold credit
  rw [avg_sum]
  apply Finset.sum_le_sum
  intro k hk
  simpa only [Nat.cast_zero,mul_zero,add_zero] using
    expected_accepted_le (leafHeader p root k) act 0 (zero k hk) c (finite k)

private theorem foreign_search (p root : PublicParameter) (j k : LeafIndex) (ne : j ≠ k)
    (m : Message) (base : Randomness) (n t : Nat) :
    QueryCostAtMost (packedSelection p root j m base n t)
      (fun x => headerCost (leafHeader p root k) (.inr x)) 0 := by
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    unfold packedSelection
    apply QueryCostAtMost.bind (a := 0) (b := 0)
    · unfold Concrete.encodingHash Concrete.oracleHash
      apply QueryCostAtMost.bind (a := 0) (b := 0)
      · apply (isWeightBound_query (spec := HashSpec) _ _).mono
        simp [headerCost,header_input,leafHeader,ne]
      · exact fun _ => isWeightBound_pure _ _ 0
    · intro out
      split
      · trivial
      · exact ih _

private theorem foreign_sign (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (ctx : SigningContext) (r : SignRequest) (st : DisclosureState) (k : LeafIndex) (ne : r.leafIndex ≠ k) :
    QueryCostAtMost (simulateQ (atTable u) (disclosureSign p ctx.root ends r.leafIndex r.message
      (ctx.bases r.leafIndex r.message) signingAttemptLimit 0 (ctx.path r.leafIndex) st.depths))
      (headerCost (leafHeader p ctx.root k)) 0 := by
  apply (isQueryBound_map_iff _ Prod.fst _ _ _).mp
  rw [disclosureSign_reply]
  apply isWeightBound_simulateQ backing (fun x => headerCost (leafHeader p ctx.root k) (.inr x)) _
    (fun x => isWeightBound_query (spec := OracleWorld) _ (.inr x))
  exact isWeightBound_map _ (foreign_search p ctx.root _ k ne ..)

private noncomputable abbrev backed {α : Type} (x : OracleComp OracleWorld α) (c : QueryCache HashSpec) :=
  (simulateQ romImpl x).run c

private noncomputable abbrev paid {α : Type} (key : LeafIndex) (p : PublicParameter)
    (u : Position → Digest) (ends : Ends) (high : Position → BitVec 112) (ctx : SigningContext)
    (x : OracleComp (OracleWorld + SigningSpec) α) (st : DisclosureState) (c : QueryCache HashSpec) :=
  avg (backed (firstAt key p u ends high ctx x st) c) (fun z => (count p ctx.root key z.2 : ℝ≥0∞))

private noncomputable def action (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (t : OracleWorld.Domain) : OracleComp OracleWorld (OracleWorld.Range t) :=
  match t with
  | .inl n => liftM (OracleWorld.query (.inl n))
  | .inr x => simulateQ backing (installed p u ends high x)

private noncomputable def stopAt (p : PublicParameter) (u : Position → Digest) (st : DisclosureState) :
    OracleWorld.Domain → Bool
  | .inl _ => false
  | .inr x => contactAt p u st.depths x

private theorem action_credit (p root : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (s : Finset LeafIndex) (t : OracleWorld.Domain)
    (c : QueryCache HashSpec) (finite : FiniteCounts p root c) :
    avg (backed (action p u ends high t) c) (fun z => credit p root s z.2) ≤
      credit p root s c + rate * (messageCalls p root (.inl t) : Nat) := by
  rcases t with n|x
  · change avg ((simulateQ romImpl (liftM (OracleWorld.query (.inl n)))).run c) _ ≤ _
    rw [simulateQ_spec_query]
    exact direct_credit p root s (.inl n) c finite
  · by_cases key : ∃ j : Position, LeanXmss.VerifierWitness.chainInput p j.1 j.2.1 j.2.2 (u j) = x
    · obtain ⟨j,rfl⟩ := key
      simp only [action,installed_hit,backed,simulateQ_pure,StateT.run_pure,avg,tsum_prEvent_pure_mul]
      exact le_self_add
    · simp only [action,installed_miss _ _ _ _ _ (not_exists.mp key)]
      change avg ((simulateQ romImpl (simulateQ backing (liftM (HashSpec.query x)))).run c) _ ≤ _
      rw [simulateQ_spec_query]
      change avg ((simulateQ romImpl (liftM (OracleWorld.query (.inr x)))).run c) _ ≤ _
      rw [simulateQ_spec_query]
      exact direct_credit p root s (.inr x) c finite

private theorem paid_direct {α : Type} (key : LeafIndex) (p : PublicParameter)
    (u : Position → Digest) (ends : Ends) (high : Position → BitVec 112) (ctx : SigningContext)
    (t : OracleWorld.Domain) (next : OracleWorld.Range t → OracleComp (OracleWorld + SigningSpec) α)
    (st : DisclosureState) (c : QueryCache HashSpec) :
    paid key p u ends high ctx (.queryBind (.inl t) next) st c =
      if stopAt p u st t then (count p ctx.root key c : ℝ≥0∞) else
        avg (backed (action p u ends high t) c) (fun z => paid key p u ends high ctx (next z.1) st z.2) := by
  have step : firstAt key p u ends high ctx (.queryBind (.inl t) next) st =
      (if stopAt p u st t then pure none else
        action p u ends high t >>= fun v => firstAt key p u ends high ctx (next v) st) := by
    cases t <;> rfl
  unfold paid
  rw [step]
  split
  · simp only [backed,simulateQ_pure,StateT.run_pure,avg,tsum_prEvent_pure_mul]
  · simp only [backed,avg,simulateQ_bind,StateT.run_bind,tsum_prEvent_bind_mul]

private noncomputable abbrev signAction (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (ctx : SigningContext) (r : SignRequest) (st : DisclosureState) :=
  simulateQ (atTable u) (disclosureSign p ctx.root ends r.leafIndex r.message
    (ctx.bases r.leafIndex r.message) signingAttemptLimit 0 (ctx.path r.leafIndex) st.depths)

private theorem paid_sign {α : Type} (key : LeafIndex) (p : PublicParameter)
    (u : Position → Digest) (ends : Ends) (high : Position → BitVec 112) (ctx : SigningContext)
    (r : SignRequest) (next : Option Signature → OracleComp (OracleWorld + SigningSpec) α)
    (st : DisclosureState) (c : QueryCache HashSpec) :
    paid key p u ends high ctx (.queryBind (.inr r) next) st c =
      if r.leafIndex = key then (count p ctx.root key c : ℝ≥0∞) else
        avg (backed (signAction p u ends ctx r st) c)
          (fun z => paid key p u ends high ctx (next z.1.1) ⟨z.1.2,st.log ++ [⟨r,z.1.1⟩]⟩ z.2) := by
  have step : firstAt key p u ends high ctx (.queryBind (.inr r) next) st =
      (if r.leafIndex = key then pure (some r.message) else
        signAction p u ends ctx r st >>= fun z => firstAt key p u ends high ctx (next z.1)
          ⟨z.2,st.log ++ [⟨r,z.1⟩]⟩) := by
    unfold firstAt
    rw [cutRequest]
    split <;> rfl
  unfold paid
  rw [step]
  split
  · simp only [backed,simulateQ_pure,StateT.run_pure,avg,tsum_prEvent_pure_mul]
  · simp only [backed,avg,simulateQ_bind,StateT.run_bind,tsum_prEvent_bind_mul]

private theorem avg_mono {α : Type} (act : ProbComp α) (f g : α → ℝ≥0∞)
    (h : ∀ z ∈ support act, f z ≤ g z) : avg act f ≤ avg act g := by
  apply tsum_le_tsum
  intro z
  by_cases mem : z ∈ support act
  · exact mul_le_mul_right (h z mem) _
  · simp only [prEvent_eq_zero_of_not_mem_support _ mem,zero_mul,le_refl]

private theorem avg_shift {α : Type} (act : ProbComp α) (f : α → ℝ≥0∞) (r : ℝ≥0∞) :
    avg act (fun z => f z + r) = avg act f + r := by
  simp only [avg,mul_add,tsum_add,ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]

private theorem sum_first_le {α : Type} (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (ctx : SigningContext)
    (x : OracleComp (OracleWorld + SigningSpec) α) (q : Nat)
    (bound : QueryCostAtMost x (messageCalls p ctx.root) q) (st : DisclosureState)
    (s : Finset LeafIndex) (c : QueryCache HashSpec) (finite : FiniteCounts p ctx.root c) :
    ∑ k ∈ s, paid k p u ends high ctx x st c ≤ credit p ctx.root s c + rate*q := by
  induction x using OracleComp.inductionOn generalizing q st s c with
  | pure a =>
    change ∑ k ∈ s, avg (pure (none,c) : ProbComp (Option Message × QueryCache HashSpec))
      (fun z => (count p ctx.root k z.2 : ℝ≥0∞)) ≤ _
    simp only [avg,tsum_prEvent_pure_mul]
    exact le_self_add
  | query_bind t next ih =>
    obtain ⟨room,tail⟩ := (isWeightBound_query_bind_iff ..).mp bound
    rw [show (liftM ((OracleWorld + SigningSpec).query t) >>= next) = .queryBind t next from rfl]
    rcases t with t|r
    · simp_rw [paid_direct]
      split
      · exact le_self_add
      · rw [← avg_sum]
        let act := backed (action p u ends high t) c
        let n := q - messageCalls p ctx.root (.inl t)
        calc
          _ ≤ avg act (fun z => credit p ctx.root s z.2 + rate * n) := by
            apply avg_mono
            intro z mem
            exact ih z.1 n (tail z.1) st s z.2 (fun k => finite_after _ _ c (finite k) z mem)
          _ ≤ _ := by
            rw [avg_shift]
            refine (add_le_add (action_credit p ctx.root u ends high s t c finite) le_rfl).trans_eq ?_
            rw [add_assoc,← mul_add,← Nat.cast_add,Nat.add_sub_of_le room]
    · let rest := s.erase r.leafIndex
      let act := backed (signAction p u ends ctx r st) c
      have one (k) (hk : k ∈ rest) : paid k p u ends high ctx (.queryBind (.inr r) next) st c =
          avg act (fun z => paid k p u ends high ctx (next z.1.1) ⟨z.1.2,st.log ++ [⟨r,z.1.1⟩]⟩ z.2) := by
        rw [paid_sign,ite_eq_right (Finset.ne_of_mem_erase hk).symm]
      have other : ∑ k ∈ rest, paid k p u ends high ctx (.queryBind (.inr r) next) st c ≤ credit p ctx.root rest c + rate*q := by
        rw [Finset.sum_congr rfl one,← avg_sum]
        calc
          _ ≤ avg act (fun z => credit p ctx.root rest z.2 + rate*q) := by
            apply avg_mono
            intro z mem
            exact ih z.1.1 q (tail z.1.1) _ rest z.2 (fun k => finite_after _ _ c (finite k) z mem)
          _ ≤ _ := by
            rw [avg_shift]
            exact add_le_add (free_credit p ctx.root rest _ c finite fun k hk =>
              foreign_sign p u ends ctx r st k (Finset.ne_of_mem_erase hk).symm) le_rfl
      by_cases member : r.leafIndex ∈ s
      · rw [← Finset.add_sum_erase _ _ member,paid_sign,ite_eq_left rfl]
        apply (add_le_add le_rfl other).trans_eq
        exact (add_assoc ..).symm.trans (congrArg (· + rate*q)
          (Finset.add_sum_erase s (fun k => (count p ctx.root k c : ℝ≥0∞)) member))
      · simpa only [rest,Finset.erase_eq_of_notMem member] using other

private theorem header_none_of_site {p : PublicParameter} {s : LeanXmss.VerifierWitness.StructuralSite}
    {x : HashInput} (site : LeanXmss.VerifierWitness.AtSite p s x) : header x = none := by
  have outside : ¬ ∃ v, pack v = x := by
    rintro ⟨⟨⟨p',root,k⟩,m,r⟩,eq⟩
    apply LeanXmss.VerifierWitness.atSite_ne_digest site r p' root m k
    rw [message_input]
    exact eq.symm
  simp [header,Function.partialInv,outside]

/-- Key generation has queried no packed message header when the adversary first receives
its public key. This applies to every supported cache, independently of the hidden table. -/
theorem setup_accepted_empty (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (root : Digest) (c : QueryCache HashSpec)
    (setup : (root,c) ∈ support ((simulateQ randomOracle (endpointNode p ends treeHeight Concrete.rootNode)).run ∅))
    (k : LeafIndex) : acceptedAddresses (leafHeader p root k) c = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hdr,w,stored,_⟩
  obtain ⟨s,rfl⟩ := canonical_of_entry p u ends root c setup x w stored
  rw [header_none_of_site (canonicalInput_atSite ..)] at hdr
  cases hdr

/-- Across all first requests, the expected total number of accepted entries already
in the backing cache is at most the acceptance rate times the adversary's direct hash
budget. The cache at termination is included for leaves that receive no request. -/
theorem packed_first_accepted_le (a : Adversary1) (pk : PublicKey) (q : Nat) (bound : OwnBound1 a q)
    (u : Position → Digest) (ends : Ends) (high : Position → BitVec 112) (rnd : RandomizerOutputs)
    (c : QueryCache HashSpec) (setup : (pk.root,c) ∈ support ((simulateQ randomOracle
      (endpointNode pk.parameter ends treeHeight Concrete.rootNode)).run ∅)) :
    let ctx := signingContext pk.parameter pk.root ends rnd c
    ∑ k : LeafIndex, ∑' z, Pr{let v ← (simulateQ romImpl (firstAt k pk.parameter u ends high ctx
      ((toModelAdversary a).main pk) ⟨initialDepths,[]⟩)).run c}[v = z] *
      ((acceptedAddresses (leafHeader pk.parameter pk.root k) z.2).ncard : ℝ≥0∞) ≤
        Pr{let w ← $ᵗ HashOutput}[w ∈ accepted] * q := by
  intro ctx
  have h := (direct_cost a pk q bound).mono_weight (w := messageCalls pk.parameter pk.root) (by
    rintro ((n|x)|r)
    · exact le_rfl
    · classical
      change (if _ then 1 else 0) ≤ 1
      split <;> decide
    · exact le_rfl)
  have clear := setup_accepted_empty pk.parameter u ends pk.root c setup
  have result := sum_first_le pk.parameter u ends high ctx _ q h ⟨initialDepths,[]⟩ Finset.univ c
    (fun k => by change (acceptedAddresses (leafHeader pk.parameter pk.root k) c).Finite; rw [clear k]; exact Set.finite_empty)
  simpa only [ctx,signingContext,credit,count,clear,Set.ncard_empty,Nat.cast_zero,Finset.sum_const_zero,zero_add] using result

end XmssSecurity.Bridge
end
