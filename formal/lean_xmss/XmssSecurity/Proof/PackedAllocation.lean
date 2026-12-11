module

public import XmssSecurity.Proof.PackedTranscriptRisk
public import XmssSecurity.Proof.PackedFirstMatch
import all XmssSecurity.Proof.PackedTranscriptRisk
import all XmssSecurity.Proof.PackedFirstCredit
import all XmssSecurity.Proof.PackedFirstRequest
import all XmssSecurity.Proof.FirstChainContact

/-!
# Allocation of first-signature charges to distinct leaves

The stopped transcript and the per-leaf first-request prefixes share all
oracle answers up to the corresponding stopping time. Splitting a signing
charge by its leaf spends each prefix at most once.
-/

public section
namespace XmssSecurity.Bridge.PackedAccounting
open Common OracleSpec OracleComp LeanXmss.ProgrammedChains LeanXmss.VerifierWitness PackedSelection
open scoped ENNReal BigOperators
set_option backward.isDefEq.respectTransparency false

/-- Accumulated direct-query weights along the physical transcript stopped
at the first concealed-chain contact. The weight may depend on the signing
history, so queries to the same address may change price after a response. -/
noncomputable def directSpent {α : Type} (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (ctx : SigningContext)
    (price : PackedLog → HashInput → ℝ≥0∞) :
    OracleComp TranscriptCalls α → DisclosureState → HashSpec.QueryCache → ℝ≥0∞
  | .pure _, _, _ => 0
  | .queryBind (.inl (.inl n)) f, st, c => mean ((HashSpec.romImpl (.inl n)).run c)
      fun z ↦ directSpent p u ends high ctx price (f z.1) st z.2
  | .queryBind (.inl (.inr x)) f, st, c => if contactAt p u st.depths x then 0 else price (entries st) x +
      mean (backed (hashAction p u ends high x) c) fun z ↦ directSpent p u ends high ctx price (f z.1) st z.2
  | .queryBind (.inr r) f, st, c =>
    mean (backed (signerStep p u ends ctx r st.depths) c) fun z ↦
      directSpent p u ends high ctx price (f z.1.1) ⟨z.1.2,st.log ++ [⟨r,z.1.1⟩]⟩ z.2

private noncomputable def selectedAt (p : PublicParameter) (ctx : SigningContext) (k : LeafIndex)
    (z : Option Message × HashSpec.QueryCache) : ℝ≥0∞ :=
  match z.1 with
  | none => 0
  | some m => selectedMatchProbability p ctx.root k m (ctx.bases k m) z.2

/-- First-request partner probability on a continuation already in progress.
A stopped or terminated prefix contributes zero. -/
noncomputable def pending {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext) (k : LeafIndex)
    (x : OracleComp TranscriptCalls α) (d : DisclosureState) (c : HashSpec.QueryCache) : ℝ≥0∞ :=
  mean (backed (firstAt k p u ends high ctx x d) c) fun z ↦ selectedAt p ctx k z

private theorem mean_add_sum {α : Type} (step : ProbComp α) (price : α → ℝ≥0∞)
    (s : Finset LeafIndex) (f : LeafIndex → α → ℝ≥0∞) :
    mean step (fun z ↦ price z + ∑ k ∈ s, f k z) =
      mean step price + ∑ k ∈ s, mean step (f k) := by
  change XmssSecurity.Bridge.avg step (fun z ↦ price z + ∑ k ∈ s, f k z) = XmssSecurity.Bridge.avg step price + ∑ k ∈ s, XmssSecurity.Bridge.avg step (f k)
  rw [← XmssSecurity.Bridge.avg_sum]
  simp only [XmssSecurity.Bridge.avg,mul_add,tsum_add]

private theorem mean_le {α : Type} {x : ProbComp α} {f g : α → ℝ≥0∞} (h : ∀ z, f z ≤ g z) :
    mean x f ≤ mean x g := tsum_le_tsum fun z ↦ mul_le_mul_right (h z) _

private theorem mean_bind {α β : Type} (step : OracleComp OracleWorld α) (tail : α → OracleComp OracleWorld β)
    (c : HashSpec.QueryCache) (pay : β × HashSpec.QueryCache → ℝ≥0∞) :
    mean (backed (step >>= tail) c) pay =
      mean (backed step c) (fun z ↦ mean (backed (tail z.1) z.2) pay) := by
  rw [backed,simulateQ_bind,StateT.run_bind,mean,tsum_prEvent_bind_mul]
  rfl

attribute [local irreducible] selectedAt contactAt
private theorem paid_coin {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext)
    (k : LeafIndex) (n : unifSpec.Domain) (f : unifSpec.Range n → OracleComp TranscriptCalls α)
    (d : DisclosureState) (c : HashSpec.QueryCache) :
    pending p u ends high ctx k (.queryBind (.inl (.inl n)) f) d c =
      mean ((HashSpec.romImpl (.inl n)).run c) (fun z ↦ pending p u ends high ctx k (f z.1) d z.2) := by
  rw [pending,firstAt,cutRequest,installedUntilWith]
  change mean (backed ((liftM (OracleWorld.query (.inl n)) : OracleComp OracleWorld _) >>= fun v ↦ firstAt k p u ends high ctx (f v) d) c) _ = _
  rw [mean_bind]
  simp only [backed,simulateQ_spec_query]
  rfl

private theorem paid_hash {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext) (k : LeafIndex)
    (y : HashInput) (f : HashOutput → OracleComp TranscriptCalls α) (d : DisclosureState) (c : HashSpec.QueryCache)
    (pass : contactAt p u d.depths y = false) :
    pending p u ends high ctx k (.queryBind (.inl (.inr y)) f) d c =
      mean (backed (hashAction p u ends high y) c) (fun z ↦ pending p u ends high ctx k (f z.1) d z.2) := by
  rw [pending,firstAt,cutRequest,installedUntilWith]
  simp only [Bool.true_and,pass,Bool.false_eq_true,ite_false,mean_bind]
  rfl

private theorem paid_signing {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext) (k : LeafIndex) (r : SignRequest)
    (f : Option Signature → OracleComp TranscriptCalls α) (d : DisclosureState) (c : HashSpec.QueryCache) :
    pending p u ends high ctx k (.queryBind (.inr r) f) d c =
      if r.leafIndex = k then selectedMatchProbability p ctx.root k r.message (ctx.bases k r.message) c else
      mean (backed (signerStep p u ends ctx r d.depths) c)
        (fun z ↦ pending p u ends high ctx k (f z.1.1) ⟨z.1.2,d.log ++ [⟨r,z.1.1⟩]⟩ z.2) := by
  have step : firstAt k p u ends high ctx (.queryBind (.inr r) f) d =
      (if r.leafIndex = k then pure (some r.message) else
        signerStep p u ends ctx r d.depths >>= fun z => firstAt k p u ends high ctx (f z.1)
          ⟨z.2,d.log ++ [⟨r,z.1⟩]⟩) := by
    unfold firstAt
    rw [cutRequest]
    split <;> rfl
  rw [pending,step]
  split
  · simp only [backed,simulateQ_pure,StateT.run_pure,mean,tsum_prEvent_pure_mul,selectedAt]
  · rw [mean_bind]
    rfl

noncomputable def recordedPrice (p root : PublicParameter) (honest : StructuralSite → HashInput)
    (log : PackedLog) (x : HashInput) : ℝ≥0∞ := (recordedFee p root honest log (.inr x) : ℝ≥0∞)/2^144

/-- Split the joint cost into direct-query charges and a sum over the leaves
still available for their first signing request. Each leaf is erased when
its request arrives, even if signing fails. -/
theorem risk_le_direct_add_pending {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext)
    (honest : StructuralSite → HashInput) (x : OracleComp TranscriptCalls α) (st : DisclosureState)
    (c : HashSpec.QueryCache) (s : Finset LeafIndex)
    (cover : ∀ k, k ∉ (entries st).map (fun z ↦ z.1.leafIndex) → k ∈ s) :
    transcriptRisk p u ends high ctx honest x st c ≤
      directSpent p u ends high ctx (recordedPrice p ctx.root honest) x st c +
        ∑ k ∈ s, pending p u ends high ctx k x st c := by
  classical
  induction x using OracleComp.inductionOn generalizing st c s with
  | pure a => exact bot_le
  | query_bind t f ih =>
    change transcriptRisk _ _ _ _ _ _ (.queryBind t f) _ _ ≤ directSpent _ _ _ _ _ _ (.queryBind t f) _ _ + _
    rcases t with (n | y) | r
    · rw [transcriptRisk,directSpent]
      have swap (j : LeafIndex) := paid_coin p u ends high ctx j n f st c
      change _ ≤ _ + ∑ j ∈ s, pending _ _ _ _ _ j (.queryBind (.inl (.inl n)) f) _ _
      simp_rw [swap]
      rw [← mean_add_sum]
      exact mean_le fun z ↦ ih z.1 st z.2 s cover
    · rw [transcriptRisk,directSpent]
      split
      · exact bot_le
      · rename_i notHit
        have pass : contactAt p u st.depths y = false := Bool.eq_false_iff.mpr notHit
        have swap (j : LeafIndex) := paid_hash p u ends high ctx j y f st c pass
        change _ ≤ (_ + _) + ∑ j ∈ s, pending _ _ _ _ _ j (.queryBind (.inl (.inr y)) f) _ _
        simp_rw [swap]
        rw [add_assoc,← mean_add_sum]
        apply add_le_add le_rfl
        exact mean_le fun z ↦ ih z.1 st z.2 s cover
    · let sign := backed (signerStep p u ends ctx r st.depths) c
      let next (z : (Option Signature × Depths) × HashSpec.QueryCache) : DisclosureState := ⟨z.1.2,st.log ++ [⟨r,z.1.1⟩]⟩
      let rest := s.erase r.leafIndex
      let later (z : (Option Signature × Depths) × HashSpec.QueryCache) :=
        directSpent p u ends high ctx (recordedPrice p ctx.root honest) (f z.1.1) (next z) z.2
      let paid (j : LeafIndex) := pending p u ends high ctx j (.queryBind (.inr r) f) st c
      have tailCover (z) : ∀ j, j ∉ (entries (next z)).map (fun w ↦ w.1.leafIndex) → j ∈ rest := by
        intro j free
        simp only [next,entries,List.map_append,List.map_cons,List.map_nil,
          List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at free
        exact Finset.mem_erase.mpr ⟨free.2,cover j free.1⟩
      have more : mean sign (fun z ↦ transcriptRisk p u ends high ctx honest (f z.1.1) (next z) z.2) ≤
          mean sign later + ∑ j ∈ rest, paid j := by
        refine (mean_le (fun z ↦ ih z.1.1 (next z) z.2 rest (tailCover z))).trans_eq ?_
        rw [mean_add_sum]
        apply congrArg (_ + ·)
        apply Finset.sum_congr rfl
        intro j mem
        exact (paid_signing p u ends high ctx j r f st c).trans
          (ite_eq_right (Finset.ne_of_mem_erase mem).symm) |>.symm
      rw [transcriptRisk,directSpent]
      change selectionCharge p ctx r (entries st) c + _ ≤ mean sign later + ∑ j ∈ s, paid j
      refine (add_le_add le_rfl more).trans ?_
      by_cases mem : r.leafIndex ∈ s
      · have used : selectionCharge p ctx r (entries st) c ≤ paid r.leafIndex := by
          dsimp only [paid]
          rw [paid_signing,ite_eq_left rfl,selectionCharge]
          split <;> first | exact le_rfl | exact bot_le
        rw [← Finset.add_sum_erase s paid mem]
        exact (add_le_add used le_rfl).trans_eq (by ac_rfl)
      · have notFirst : ¬ (SigningTranscript.Valid (entries st) ∧ unused r (entries st)) :=
          fun h ↦ mem (cover _ h.2)
        rw [selectionCharge,ite_eq_right notFirst,zero_add]
        exact le_of_eq (by rw [show rest = s from Finset.erase_eq_of_notMem mem])

end XmssSecurity.Bridge.PackedAccounting
end
