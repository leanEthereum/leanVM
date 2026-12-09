module

public import XmssSecurity.Proof.TranscriptAllocation
import all XmssSecurity.Proof.TranscriptRisk
import all XmssSecurity.Proof.TranscriptSelection
import all XmssSecurity.Proof.TranscriptAllocation
import all XmssSecurity.Proof.HeaderCacheMoment
import all XmssSecurity.Proof.FirstRequestSum
import all XmssSecurity.Proof.UniformDerivations
import all XmssSecurity.Proof.TableSelection
import all XmssSecurity.Proof.CleanReplay
import all XmssSecurity.Proof.VerifiedQueries
import all XmssSecurity.Proof.SignedCache

/-!
# Occupied first-request addresses are paid by the stopped execution

The cache may contain previous honest work. At a given leaf only a direct
query under its message header, before its first request, can increase its
first-request occupancy. These charges follow the same execution as the
structural and post-signature witnesses.
-/

public section
namespace LeanXmss.ProgrammedChains
open HashSig HashSig.OverPermutation OracleSpec OracleComp Common Common.SufCma
open VerifierWitness RandomizerSelection DerivationTable
open scoped ENNReal BigOperators

private noncomputable abbrev size (h : HashInput) (c : HashSpec.QueryCache) := (occupiedAddresses h c).ncard

private theorem size_step (h : HashInput) (t : World.Domain) (c : HashSpec.QueryCache)
    (z : World.Range t × HashSpec.QueryCache) (hz : z ∈ support ((HashSpec.romImpl t).run c)) :
    size h z.2 ≤ size h c + headerCost h t := by
  obtain same | ⟨s,w,rfl,_,added⟩ := romImpl_step t c hz
  · rw [same]; exact Nat.le_add_right ..
  · rw [added]
    change (occupiedAddresses h (c.cacheQuery s w)).ncard ≤ _ + (if header s = h then 1 else 0)
    rw [occupied_update]
    split
    · exact Set.ncard_insert_le ..
    · exact le_rfl

private theorem size_run {α : Type} (h : HashInput) (x : OracleComp World α) (q : Nat)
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
noncomputable def beforePrice (p : PublicParameter) (k : LeafIndex) (log : LeanXmss.DerivationTable.SigningLog)
    (x : HashInput) : ℝ≥0∞ := by
  classical exact if k ∈ log.map (fun z ↦ z.1.leafIndex) then 0 else (headerCost (leafHeader p k) (.inr x) : ℕ)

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
    (ends : Ends) (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (k : LeafIndex)
    (x : OracleComp TranscriptCalls α) (d : Depths) (c : HashSpec.QueryCache) :=
  mean (backed (beforeRequest p u ends high bases k x d) c) fun z ↦ (size (leafHeader p k) z.2 : ℝ≥0∞)

attribute [local irreducible] endpointTree beforeRequest disclosureSign installed directSpent

private theorem hash_size (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (h : HashInput) (x : HashInput) (c : HashSpec.QueryCache)
    (z : HashOutput × HashSpec.QueryCache) (hz : z ∈ support (backed (hashAction p u ends high x) c)) :
    size h z.2 ≤ size h c + headerCost h (.inr x) := by
  apply size_run h _ _ _ c z hz
  by_cases found : ∃ a : Position, chainInput p a.1 a.2.1 a.2.2 (u a) = x
  · obtain ⟨i,rfl⟩ := found
    rw [hashAction,installed_hit,simulateQ_pure]
    exact isWeightBound_pure _ _ _
  · rw [show hashAction p u ends high x = hq (hs := HashSpec) x by
          dsimp only [hashAction]; rw [installed_miss _ _ _ _ _ (not_exists.mp found)]; rfl]
    exact isWeightBound_query (spec := World) _ (.inr x)

private theorem beforeSize_le {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (k : LeafIndex)
    (x : OracleComp TranscriptCalls α) (st : DisclosureState) (c : HashSpec.QueryCache)
    (fresh : k ∉ (entries st).map (fun v ↦ v.1.leafIndex)) :
    beforeSize p u ends high bases k x st.depths c ≤ (size (leafHeader p k) c : ℝ≥0∞) +
      directSpent p u ends high bases (beforePrice p k) x st c := by
  let h := leafHeader p k
  induction x using OracleComp.inductionOn generalizing st c with
  | pure a =>
    change mean (backed (beforeRequest p u ends high bases k (.pure a) st.depths) c) _ ≤ _ + directSpent _ _ _ _ _ _ (.pure a) st c
    rw [beforeRequest,directSpent,backed,simulateQ_pure,StateT.run_pure]
    rw [mean,tsum_prEvent_pure_mul,add_zero]
  | query_bind t f ih =>
    change mean (backed (beforeRequest _ _ _ _ _ _ (.queryBind t f) _) c) _ ≤ _ + directSpent _ _ _ _ _ _ (.queryBind t f) _ _
    rcases t with (coin | y) | r
    · rw [beforeRequest,directSpent]
      change mean (backed ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun v ↦ beforeRequest p u ends high bases k (f v) st.depths) c) _ ≤ _
      rw [mean_bind]
      change mean ((HashSpec.romImpl (.inl coin)).run c) _ ≤ _
      rw [← mean_const_add]
      apply mean_mono_support
      intro z hz
      have inc := size_step h (.inl coin) c z hz
      change size h z.2 ≤ size h c + 0 at inc
      exact (ih z.1 st z.2 fresh).trans (add_le_add (Nat.cast_le.mpr (by omega)) le_rfl)
    · rw [beforeRequest,directSpent]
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
    · rw [beforeRequest,directSpent]
      split
      · simp only [backed,simulateQ_pure,StateT.run_pure,mean,tsum_prEvent_pure_mul,le_self_add]
      · rename_i other
        rw [mean_bind,← mean_const_add]
        apply mean_mono_support
        intro z hz
        let next : DisclosureState := ⟨z.1.2,st.log ++ [⟨r,z.1.1⟩]⟩
        have outside : k ∉ (entries next).map (fun w ↦ w.1.leafIndex) := by
          simpa only [next,entries,List.map_append,List.map_cons,List.map_nil,Rpm.SufCma.logEntry,
            List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] using And.intro fresh (Ne.symm other)
        have inc := size_run h _ 0 (other_sign_free p u ends bases r st.depths k other) c z hz
        exact (ih z.1.1 next z.2 outside).trans (add_le_add (Nat.cast_le.mpr (by omega)) le_rfl)

/-- Expected spending of one direct-query price after key generation. -/
noncomputable def setupSpent (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (a : HashAdversary)
    (price : DerivationTable.SigningLog → HashInput → ℝ≥0∞) :=
  mean (setupDraw p ends) fun z ↦ directSpent p u ends high bases price
    (submitAndVerify a (PublicKeyFields.toPublicKey ⟨z.1,p⟩)) ⟨initialDepths,[]⟩ z.2

/-- The occupancy term at a leaf's first request is funded solely by direct
queries in the same installed execution, before any request at that leaf. -/
theorem prefixOccupancy_le_spent (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (k : LeafIndex) (a : HashAdversary) :
    prefixOccupancy p u ends high k (verifiedCaller a) ≤ (∑ t : BaseTable, setupSpent p u ends high
      (fun j m ↦ t (j,m)) a (beforePrice p k)) / Fintype.card BaseTable := by
  apply ENNReal.div_le_div _ le_rfl
  apply Finset.sum_le_sum
  intro t _
  let bases := fun j m ↦ t (j,m)
  let h := leafHeader p k
  change mean (backed (firstOnTranscript p u ends high bases k (verifiedCaller a)) ∅)
    (fun z ↦ (size h z.2 : ℝ≥0∞)) ≤ _
  rw [firstOnTranscript,mean_bind]
  unfold setupSpent
  apply mean_mono_support
  rintro ⟨root,c⟩ reached
  let pk := PublicKeyFields.toPublicKey ⟨root,p⟩
  have room : QueryCostAtMost (simulateQ backing (endpointTree p ends logLifetime 0)) (headerCost h) 0 :=
    DerivationTable.lift_header h (endpointTree p ends logLifetime 0) 0 (tree_free p ends k ..)
  have empty : occupiedAddresses h ∅ = ∅ := by ext x; simp [occupiedAddresses]
  have zero : size h c = 0 := by
    have hb := size_run h _ 0 room ∅ (root,c) reached
    simpa only [size,empty,Set.ncard_empty,zero_add,Nat.le_zero] using hb
  change beforeSize p u ends high bases k ((verifiedCaller a) pk) initialDepths c ≤ _
  unfold beforeSize
  rw [verifiedCaller,before_map]
  exact (beforeSize_le p u ends high bases k (submitAndVerify a pk) ⟨initialDepths,[]⟩ c (by simp [entries])).trans_eq
    (by rw [show size (leafHeader p k) c = 0 from zero,Nat.cast_zero,zero_add])

private theorem sum_before_price (p : PublicParameter) (log : SigningLog) (x : HashInput) :
    (∑ k, beforePrice p k log x) = ((∑ k ∈ Finset.univ.filter (fun k ↦ k ∉ log.map (fun z ↦ z.1.leafIndex)),
      headerCost (leafHeader p k) (.inr x) : Nat) : ℝ≥0∞) := by
  classical
  simp only [Nat.cast_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases known : k ∈ log.map (fun z ↦ z.1.leafIndex) <;> simp [beforePrice,known]

private noncomputable def rawPrice (p : PublicParameter) (honest : StructuralSite → HashInput) (log : SigningLog) (x : HashInput) :=
  recordedFee p honest log (.inr x) + 2 * (∑ k ∈ Finset.univ.filter (fun k ↦ k ∉ log.map (fun z ↦ z.1.leafIndex)),
    headerCost (leafHeader p k) (.inr x))

private theorem raw_hidden_le (p : PublicParameter) (honest : StructuralSite → HashInput) (log : SigningLog) (x : HashInput) :
    rawPrice p honest log x + chainFee p x ≤ 2 := by
  classical
  let s := Finset.univ.filter fun k ↦ k ∉ log.map (fun z ↦ z.1.leafIndex)
  have cap := direct_charges_le_two p honest log s (fun _ hk ↦ (Finset.mem_filter.mp hk).2) x
  simpa only [rawPrice,s,add_comm (recordedFee p honest log (.inr x))] using cap

private theorem raw_eq (p : PublicParameter) (honest : StructuralSite → HashInput) (log : SigningLog) (x : HashInput) :
    (rawPrice p honest log x : ℝ≥0∞)/2^144 = recordedPrice p honest log x + (2/2^144) * ∑ k, beforePrice p k log x := by
  rw [rawPrice,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ENNReal.add_div,sum_before_price]
  unfold recordedPrice
  congr 1
  simp only [div_eq_mul_inv]
  ac_rfl

private theorem combine_mean {β : Type} (step : ProbComp β) (f : β → ℝ≥0∞) (g : LeafIndex → β → ℝ≥0∞)
    (w : ℝ≥0∞) : mean step (fun z ↦ f z + w * ∑ k, g k z) =
      mean step f + w * ∑ k, mean step (g k) := by
  simp only [Finset.mul_sum]
  rw [mean_add_sum]
  apply congrArg (mean step f + ·)
  apply Finset.sum_congr rfl
  intro k _
  unfold mean
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun z ↦ mul_left_comm _ w (g k z)

private theorem direct_combine {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (honest : StructuralSite → HashInput)
    (x : OracleComp TranscriptCalls α) (st : DisclosureState) (c : HashSpec.QueryCache) :
    let spent := fun price ↦ directSpent p u ends high bases price x st c
    spent (fun log y ↦ (rawPrice p honest log y : ℝ≥0∞)/2^144) =
      spent (recordedPrice p honest) + (2/2^144) * ∑ k, spent (beforePrice p k) := by
  dsimp only
  induction x using OracleComp.inductionOn generalizing st c with
  | pure a =>
    change directSpent _ _ _ _ _ _ (.pure a) _ _ = directSpent _ _ _ _ _ _ (.pure a) _ _ + _ * ∑ k, directSpent _ _ _ _ _ (beforePrice p k) (.pure a) _ _
    simp only [directSpent,Finset.sum_const_zero,mul_zero,add_zero]
  | query_bind t f ih =>
    change directSpent _ _ _ _ _ _ (.queryBind t f) _ _ = directSpent _ _ _ _ _ _ (.queryBind t f) _ _ +
      _ * ∑ k, directSpent _ _ _ _ _ (beforePrice p k) (.queryBind t f) _ _
    rcases t with (coin | y) | r
    · simp only [directSpent]
      simp_rw [ih]
      exact combine_mean ..
    · simp only [directSpent]
      split
      · simp
      · rw [raw_eq]
        simp_rw [ih]
        rw [combine_mean,Finset.sum_add_distrib,mul_add]
        exact add_add_add_comm _ _ _ _
    · simp only [directSpent]
      simp_rw [ih]
      exact combine_mean ..

private theorem raw_le_verifierFee (p : PublicParameter) (honest : StructuralSite → HashInput)
    (log : SigningLog) (x : HashInput) : rawPrice p honest log x ≤ Verification.verifierFee p 2 1 x := by
  classical
  unfold Verification.verifierFee
  split
  · exact (Nat.le_add_right _ _).trans (raw_hidden_le p honest log x)
  · rename_i outside
    unfold rawPrice
    have zero (k : LeafIndex) : headerCost (leafHeader p k) (.inr x) = 0 :=
      ite_eq_right (fun hit ↦ outside ⟨k,hit⟩)
    simp only [zero,Finset.sum_const_zero,mul_zero,add_zero]
    exact recordedFee_le_one p honest log x

private theorem mean_le_const {β : Type} (step : ProbComp β) (f : β → ℝ≥0∞) (v : ℝ≥0∞)
    (cap : ∀ z, f z ≤ v) : mean step f ≤ v := by
  exact (mean_le (x := step) cap).trans_eq (by rw [mean,ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul])

private theorem raw_spent_le {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (honest : StructuralSite → HashInput)
    (x : OracleComp TranscriptCalls α) (n : Nat) (bound : QueryCostAtMost x (directFee p 2 1) n)
    (st : DisclosureState) (c : HashSpec.QueryCache) :
    directSpent p u ends high bases (fun log y ↦ (rawPrice p honest log y : ℝ≥0∞)/2^144) x st c ≤ (n : ℝ≥0∞)/2^144 := by
  induction x using OracleComp.inductionOn generalizing st c n with
  | pure a =>
    change directSpent _ _ _ _ _ _ (.pure a) _ _ ≤ _
    rw [directSpent]; exact bot_le
  | query_bind t f ih =>
    obtain ⟨room,tail⟩ := (isWeightBound_query_bind_iff ..).mp bound
    change directSpent _ _ _ _ _ _ (.queryBind t f) _ _ ≤ _
    rcases t with (coin | y) | r
    · rw [directSpent]; exact mean_le_const _ _ _ fun z ↦ ih z.1 n (tail z.1) st z.2
    · rw [directSpent]
      split
      · exact bot_le
      · let fee := Verification.verifierFee p 2 1 y
        have fr : fee ≤ n := room
        have cap := ENNReal.div_le_div (Nat.cast_le (α := ℝ≥0∞).mpr (raw_le_verifierFee p honest (entries st) y))
          (le_refl (2^144 : ℝ≥0∞))
        apply (add_le_add cap (mean_le_const (backed (hashAction p u ends high y) c) _ _ fun z ↦ ih z.1 (n-fee) (tail z.1) st z.2)).trans_eq
        rw [← ENNReal.add_div,← Nat.cast_add,Nat.add_sub_of_le fr]
    · rw [directSpent]; exact mean_le_const _ _ _ fun z ↦ ih z.1.1 n (tail z.1.1) _ z.2

private theorem double_fee {α : Type} (p : PublicParameter) (x : OracleComp TranscriptCalls α)
    (q : Nat) (bound : QueryCostAtMost x advHashCalls q) : QueryCostAtMost x (directFee p 2 1) (2*q) := by
  induction x using OracleComp.inductionOn generalizing q with
  | pure a => exact isWeightBound_pure _ _ _
  | query_bind t f ih =>
    obtain ⟨room,tail⟩ := (isWeightBound_query_bind_iff ..).mp bound
    have maxFee : directFee p 2 1 t ≤ 2 * advHashCalls (Req := SigningRequest) t := by
      rcases t with (n | y) | r
      · exact le_rfl
      · exact Verification.verifierFee_le _ _ _ _ 2 le_rfl (by decide)
      · exact le_rfl
    apply (isWeightBound_query_bind_iff ..).mpr
    exact ⟨by omega,fun z ↦ (ih z _ (tail z)).mono (by omega)⟩

private theorem setup_spending_le (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (a : HashAdversary)
    (q : Nat) (direct : ∀ pk, QueryCostAtMost (a pk) advHashCalls q) :
    setupDirect p u ends high bases a + (2/2^144) * ∑ k, setupSpent p u ends high bases a (beforePrice p k) ≤
      ((2*q+104 : Nat) : ℝ≥0∞) / 2^144 := by
  unfold setupDirect setupSpent
  rw [← combine_mean]
  apply mean_le_const
  rintro ⟨root,cache⟩
  let pk := PublicKeyFields.toPublicKey ⟨root,p⟩
  have param : pk.fields.parameter = p := congrArg PublicKeyFields.parameter (PublicKeyFields.toPublicKey_fields _)
  let honest := honestInput ((completed cache).compose (installed p u ends high)) (derivations p u bases)
  rw [← direct_combine p u ends high bases honest (submitAndVerify a pk) ⟨initialDepths,[]⟩ cache]
  apply raw_spent_le
  have bd := submitAndVerify_weighted a pk (2*q) 2 1 (double_fee pk.fields.parameter _ _ (direct pk))
  rwa [param] at bd

private theorem uniform_le_const {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ≥0∞) (v : ℝ≥0∞)
    (le : ∀ i, f i ≤ v) : uniformMean f ≤ v := uniformMean_le _ _ le

/-- Average the pre-signature and post-signature charges on the same signing histories. -/
private theorem setupRisk_le_spending (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (a : HashAdversary) (q : Nat) (small : q+103 ≤ 2^143)
    (direct : ∀ pk, QueryCostAtMost (a pk) advHashCalls q) :
    (∑ t : BaseTable, setupRisk p u ends high (fun j m ↦ t (j,m)) a) / Fintype.card BaseTable ≤
      uniformMean (fun t : BaseTable ↦ setupDirect p u ends high (fun j m ↦ t (j,m)) a +
        (2/2^144) * ∑ k, setupSpent p u ends high (fun j m ↦ t (j,m)) a (beforePrice p k)) := by
  let w : ℝ≥0∞ := 2/2^144
  let ds (t : BaseTable) := setupDirect p u ends high (fun j m ↦ t (j,m)) a
  let bs (k : LeafIndex) (t : BaseTable) := setupSpent p u ends high (fun j m ↦ t (j,m)) a (beforePrice p k)
  refine (setupRisk_le_direct_occupancy p u ends high a q small direct).trans ?_
  calc
    _ ≤ uniformMean ds + ∑ k, w * uniformMean (bs k) := by
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro k _
      have scale (v : ℝ≥0∞) : 2*v/2^144 = w*v := by unfold w; simp only [div_eq_mul_inv]; ac_rfl
      rw [scale]
      exact mul_le_mul_right (prefixOccupancy_le_spent p u ends high k a) _
    _ = uniformMean (fun t ↦ ds t + w * ∑ k, bs k t) := by
      have addMean {I : Type} [Fintype I] (f g : I → ℝ≥0∞) : uniformMean (fun t ↦ f t + g t) = uniformMean f + uniformMean g := by
        unfold uniformMean; rw [Finset.sum_add_distrib,ENNReal.add_div]
      have mulMean {I : Type} [Fintype I] (z : ℝ≥0∞) (f : I → ℝ≥0∞) : uniformMean (fun t ↦ z*f t) = z*uniformMean f := by
        unfold uniformMean; rw [← Finset.mul_sum]; simp only [div_eq_mul_inv,mul_assoc]
      rw [addMean,mulMean,uniformMean_sum,Finset.mul_sum]

/-- The joint cost of the two contact-free witnesses, averaged over the
actual randomizer table, is at most two units per direct query and 104 units
for verification. -/
theorem setupRisk_numerical (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (a : HashAdversary) (q : Nat) (small : q+103 ≤ 2^143)
    (direct : ∀ pk, QueryCostAtMost (a pk) advHashCalls q) :
    (∑ t : BaseTable, setupRisk p u ends high (fun j m ↦ t (j,m)) a) / Fintype.card BaseTable ≤
      ((2*q+104 : Nat) : ℝ≥0∞) / 2^144 := by
  apply (setupRisk_le_spending p u ends high a q small direct).trans
  exact uniform_le_const _ _ (fun t ↦ setup_spending_le p u ends high _ a q direct)

end LeanXmss.ProgrammedChains
end
