module

public import XmssSecurity.Proof.PackedAllocation
import all XmssSecurity.Proof.PackedTranscriptRisk
import all XmssSecurity.Proof.PackedAllocation
import all XmssSecurity.Proof.PackedHeaderMoment
import all XmssSecurity.Proof.PackedFirstCredit
import all XmssSecurity.Proof.PackedFirstRequest
import all XmssSecurity.Proof.PackedReplay
import all XmssSecurity.Proof.FirstChainContact
import all Common.RomComm

/-! # Cache occupancy charged before the first packed request at each leaf -/

public section
namespace XmssSecurity.Bridge.PackedAccounting
open OracleSpec OracleComp Common Common.SufCma LeanXmss.ProgrammedChains LeanXmss.VerifierWitness PackedSelection
open scoped ENNReal BigOperators
set_option backward.isDefEq.respectTransparency false

private noncomputable abbrev size (h : Option Slice) (c : HashSpec.QueryCache) := (occupiedAddresses h c).ncard

private theorem size_step (h : Option Slice) (t : OracleWorld.Domain) (c : HashSpec.QueryCache)
    (z : OracleWorld.Range t × HashSpec.QueryCache) (hz : z ∈ support ((HashSpec.romImpl t).run c)) :
    size h z.2 ≤ size h c + headerCost h t := by
  obtain same | ⟨s,w,rfl,_,added⟩ := romImpl_step t c hz
  · rw [same]; exact Nat.le_add_right ..
  · rw [added]
    change (occupiedAddresses h (c.cacheQuery s w)).ncard ≤ _ + (if header s = h then 1 else 0)
    rw [occupied_update]
    split
    · exact Set.ncard_insert_le ..
    · exact le_rfl

private theorem size_run {α : Type} (h : Option Slice) (x : OracleComp OracleWorld α) (q : Nat)
    (bound : QueryCostAtMost x (headerCost h) q) (c : HashSpec.QueryCache)
    (z : α × HashSpec.QueryCache) (hz : z ∈ support (backed x c)) : size h z.2 ≤ size h c + q := by
  induction x using OracleComp.inductionOn generalizing q c with
  | pure a =>
    change z ∈ support (pure (a,c) : ProbComp _) at hz
    rw [support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact Nat.le_add_right ..
  | query_bind t f ih =>
    rw [backed,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,mem_support_bind_iff] at hz
    obtain ⟨y,head,tail⟩ := hz
    obtain ⟨enough,remaining⟩ := (isWeightBound_query_bind_iff ..).mp bound
    have one := size_step h t c y head
    have rest := ih y.1 _ (remaining y.1) _ tail
    omega

/-- A leaf's pre-signature price is one only at its own header while no
request has used that leaf. Failed requests end eligibility as well. -/
noncomputable def beforePrice (p root : PublicParameter) (k : LeafIndex) (log : PackedLog)
    (x : HashInput) : ℝ≥0∞ := by
  classical exact if k ∈ log.map (fun z ↦ z.1.leafIndex) then 0 else (headerCost (leafHeader p root k) (.inr x) : ℕ)

private theorem mean_mono_support {α : Type} (step : ProbComp α) {f g : α → ℝ≥0∞}
    (le : ∀ z ∈ support step, f z ≤ g z) : mean step f ≤ mean step g := by
  apply tsum_le_tsum
  intro z
  by_cases hz : z ∈ support step
  · exact mul_le_mul_right (le z hz) _
  · simp only [prEvent_eq_zero_of_not_mem_support _ hz,zero_mul,le_refl]

private theorem mean_const_add {α : Type} (step : ProbComp α) (v : ℝ≥0∞) (f : α → ℝ≥0∞) :
    mean step (fun z ↦ v + f z) = v + mean step f := by
  simp only [mean,mul_add,tsum_add,ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]

private noncomputable abbrev beforeSize {α : Type} (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (ctx : SigningContext) (k : LeafIndex)
    (x : OracleComp TranscriptCalls α) (d : DisclosureState) (c : HashSpec.QueryCache) :=
  mean (backed (firstAt k p u ends high ctx x d) c) fun z ↦ (size (leafHeader p ctx.root k) z.2 : ℝ≥0∞)

private theorem firstAt_coin {α : Type} (k : LeafIndex) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (ctx : SigningContext) (n : unifSpec.Domain)
    (f : unifSpec.Range n → OracleComp TranscriptCalls α) (st : DisclosureState) :
    firstAt k p u ends high ctx (.queryBind (.inl (.inl n)) f) st =
      ((liftM (OracleWorld.query (.inl n)) : OracleComp OracleWorld _) >>= fun v =>
        firstAt k p u ends high ctx (f v) st) := rfl

private theorem firstAt_hash {α : Type} (k : LeafIndex) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (ctx : SigningContext) (y : HashInput)
    (f : HashOutput → OracleComp TranscriptCalls α) (st : DisclosureState) :
    firstAt k p u ends high ctx (.queryBind (.inl (.inr y)) f) st =
      (if contactAt p u st.depths y then pure none else
        hashAction p u ends high y >>= fun v => firstAt k p u ends high ctx (f v) st) := by
  unfold firstAt
  rw [cutRequest,installedUntilWith,Bool.true_and]

private theorem firstAt_sign {α : Type} (k : LeafIndex) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (ctx : SigningContext) (r : SignRequest)
    (f : Option Signature → OracleComp TranscriptCalls α) (st : DisclosureState) :
    firstAt k p u ends high ctx (.queryBind (.inr r) f) st =
      (if r.leafIndex = k then pure (some r.message) else
        signerStep p u ends ctx r st.depths >>= fun z => firstAt k p u ends high ctx (f z.1)
          ⟨z.2,st.log ++ [⟨r,z.1⟩]⟩) := by
  unfold firstAt
  rw [cutRequest]
  split <;> rfl

attribute [local irreducible] directSpent

private theorem hash_size (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (h : Option Slice) (x : HashInput) (c : HashSpec.QueryCache)
    (z : HashOutput × HashSpec.QueryCache) (hz : z ∈ support (backed (hashAction p u ends high x) c)) :
    size h z.2 ≤ size h c + headerCost h (.inr x) := by
  apply size_run h _ _ _ c z hz
  by_cases found : ∃ a : Position, chainInput p a.1 a.2.1 a.2.2 (u a) = x
  · obtain ⟨i,rfl⟩ := found
    rw [hashAction,installed_hit,simulateQ_pure]
    exact isWeightBound_pure _ _ _
  · rw [show hashAction p u ends high x = hq (hs := HashSpec) x by
          dsimp only [hashAction]; rw [installed_miss _ _ _ _ _ (not_exists.mp found)]; rfl]
    exact isWeightBound_query (spec := OracleWorld) _ (.inr x)

private theorem beforeSize_le {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext) (k : LeafIndex)
    (x : OracleComp TranscriptCalls α) (st : DisclosureState) (c : HashSpec.QueryCache)
    (fresh : k ∉ (entries st).map (fun v ↦ v.1.leafIndex)) :
    beforeSize p u ends high ctx k x st c ≤ (size (leafHeader p ctx.root k) c : ℝ≥0∞) +
      directSpent p u ends high ctx (beforePrice p ctx.root k) x st c := by
  let h := leafHeader p ctx.root k
  induction x using OracleComp.inductionOn generalizing st c with
  | pure a =>
    change mean (backed (firstAt k p u ends high ctx (.pure a) st) c) _ ≤ _ + directSpent _ _ _ _ _ _ (.pure a) st c
    rw [directSpent]
    change mean (pure (none,c) : ProbComp (Option Message × HashSpec.QueryCache)) _ ≤ _ + 0
    rw [mean,tsum_prEvent_pure_mul,add_zero]
  | query_bind t f ih =>
    change mean (backed (firstAt _ _ _ _ _ _ (.queryBind t f) _) c) _ ≤ _ + directSpent _ _ _ _ _ _ (.queryBind t f) _ _
    rcases t with (coin | y) | r
    · rw [firstAt_coin,directSpent]
      rw [mean_bind]
      change mean ((HashSpec.romImpl (.inl coin)).run c) _ ≤ _
      rw [← mean_const_add]
      apply mean_mono_support
      intro z hz
      have inc := size_step h (.inl coin) c z hz
      change size h z.2 ≤ size h c + 0 at inc
      exact (ih z.1 st z.2 fresh).trans (add_le_add (Nat.cast_le.mpr (by omega)) le_rfl)
    · rw [firstAt_hash,directSpent]
      split
      · simp only [backed,simulateQ_pure,StateT.run_pure,mean,tsum_prEvent_pure_mul,add_zero,le_refl]
      · rw [mean_bind]
        rw [← add_assoc,← mean_const_add]
        apply mean_mono_support
        intro z hz
        have inc := hash_size p u ends high h y c z hz
        apply (ih z.1 st z.2 fresh).trans
        apply add_le_add _ le_rfl
        rw [beforePrice,ite_eq_right fresh,← Nat.cast_add]
        exact Nat.cast_le.mpr inc
    · rw [firstAt_sign,directSpent]
      split
      · simp only [backed,simulateQ_pure,StateT.run_pure,mean,tsum_prEvent_pure_mul,le_self_add]
      · rename_i other
        rw [mean_bind,← mean_const_add]
        apply mean_mono_support
        intro z hz
        let next : DisclosureState := ⟨z.1.2,st.log ++ [⟨r,z.1.1⟩]⟩
        have outside : k ∉ (entries next).map (fun w ↦ w.1.leafIndex) := by
          simpa only [next,entries,List.map_append,List.map_cons,List.map_nil,
            List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] using And.intro fresh (Ne.symm other)
        have inc := size_run h _ 0 (foreign_sign p u ends ctx r st k other) c z hz
        exact (ih z.1.1 next z.2 outside).trans (add_le_add (Nat.cast_le.mpr (by omega)) le_rfl)

end XmssSecurity.Bridge.PackedAccounting
end
