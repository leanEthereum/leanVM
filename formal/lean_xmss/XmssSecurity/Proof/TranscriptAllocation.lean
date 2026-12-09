module

public import XmssSecurity.Proof.TranscriptSelection
import all XmssSecurity.Proof.TranscriptRisk
import all XmssSecurity.Proof.TranscriptSelection
import all XmssSecurity.Proof.FirstRequestSum
import all XmssSecurity.Proof.TableSelection
import all XmssSecurity.Proof.VerifiedQueries
import all XmssSecurity.Proof.CleanReplay

/-!
# Allocation of first-signature charges to distinct leaves

The stopped transcript and the per-leaf first-request prefixes share all
oracle answers up to the corresponding stopping time. Splitting a signing
charge by its leaf spends each prefix at most once.
-/

public section
namespace LeanXmss.ProgrammedChains
open HashSig HashSig.OverPermutation OracleSpec OracleComp Common Common.SufCma
open DerivationTable VerifierWitness RandomizerSelection
open scoped ENNReal BigOperators

/-- Accumulated direct-query weights along the physical transcript stopped
at the first concealed-chain contact. The weight may depend on the signing
history, so queries to the same address may change price after a response. -/
noncomputable def directSpent {α : Type} (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (price : SigningLog → HashInput → ℝ≥0∞) :
    OracleComp TranscriptCalls α → DisclosureState → HashSpec.QueryCache → ℝ≥0∞
  | .pure _, _, _ => 0
  | .queryBind (.inl (.inl n)) f, st, c => mean ((HashSpec.romImpl (.inl n)).run c)
      fun z ↦ directSpent p u ends high bases price (f z.1) st z.2
  | .queryBind (.inl (.inr x)) f, st, c => if contactAt p u st.depths x then 0 else price (entries st) x +
      mean (backed (hashAction p u ends high x) c) fun z ↦ directSpent p u ends high bases price (f z.1) st z.2
  | .queryBind (.inr r) f, st, c =>
    mean (backed (simulateQ (atTable u) (disclosureSign p ends bases r st.depths)) c) fun z ↦
      directSpent p u ends high bases price (f z.1.1) ⟨z.1.2,st.log ++ [⟨r,z.1.1⟩]⟩ z.2

/-- First-request partner probability on a continuation already in progress.
A stopped or terminated prefix contributes zero. -/
noncomputable def pending {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (k : LeafIndex)
    (x : OracleComp TranscriptCalls α) (d : Depths) (c : HashSpec.QueryCache) : ℝ≥0∞ :=
  mean (backed (beforeRequest p u ends high bases k x d) c) fun z ↦ selectedAt p k z (bases k)

private theorem mean_add_sum {α : Type} (step : ProbComp α) (price : α → ℝ≥0∞)
    (s : Finset LeafIndex) (f : LeafIndex → α → ℝ≥0∞) :
    mean step (fun z ↦ price z + ∑ k ∈ s, f k z) =
      mean step price + ∑ k ∈ s, mean step (f k) := by
  change avg step (fun z ↦ price z + ∑ k ∈ s, f k z) = avg step price + ∑ k ∈ s, avg step (f k)
  rw [← DerivationTable.avg_sum]
  simp only [avg,mul_add,tsum_add]

private theorem mean_le {α : Type} {x : ProbComp α} {f g : α → ℝ≥0∞} (h : ∀ z, f z ≤ g z) :
    mean x f ≤ mean x g := tsum_le_tsum fun z ↦ mul_le_mul_right (h z) _

private theorem mean_bind {α β : Type} (step : OracleComp World α) (tail : α → OracleComp World β)
    (c : HashSpec.QueryCache) (pay : β × HashSpec.QueryCache → ℝ≥0∞) :
    mean (backed (step >>= tail) c) pay =
      mean (backed step c) (fun z ↦ mean (backed (tail z.1) z.2) pay) := by
  rw [backed,simulateQ_bind,StateT.run_bind,mean,tsum_prEvent_bind_mul]
  rfl

attribute [local irreducible] beforeRequest selectedAt disclosureSign installed contactAt
private theorem paid_coin {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (k : LeafIndex) (n : unifSpec.Domain) (f : unifSpec.Range n → OracleComp TranscriptCalls α)
    (d : Depths) (c : HashSpec.QueryCache) :
    pending p u ends high bases k (.queryBind (.inl (.inl n)) f) d c =
      mean ((HashSpec.romImpl (.inl n)).run c) (fun z ↦ pending p u ends high bases k (f z.1) d z.2) := by
  rw [pending,beforeRequest]
  change mean (backed ((liftM (World.query (.inl n)) : OracleComp World _) >>= fun v ↦ beforeRequest p u ends high bases k (f v) d) c) _ = _
  rw [mean_bind]
  simp only [backed,simulateQ_spec_query]
  rfl

private theorem paid_hash {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (k : LeafIndex)
    (y : HashInput) (f : HashOutput → OracleComp TranscriptCalls α) (d : Depths) (c : HashSpec.QueryCache)
    (pass : contactAt p u d y = false) :
    pending p u ends high bases k (.queryBind (.inl (.inr y)) f) d c =
      mean (backed (hashAction p u ends high y) c) (fun z ↦ pending p u ends high bases k (f z.1) d z.2) := by
  rw [pending,beforeRequest]
  simp only [pass,Bool.false_eq_true,ite_false,mean_bind]
  rfl

private theorem paid_signing {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (k : LeafIndex) (r : SigningRequest)
    (f : Option Signature → OracleComp TranscriptCalls α) (d : Depths) (c : HashSpec.QueryCache) :
    pending p u ends high bases k (.queryBind (.inr r) f) d c =
      if r.leafIndex = k then selectedMatchProbability p k r.message (bases k r.message) c else
      mean (backed (simulateQ (atTable u) (disclosureSign p ends bases r d)) c)
        (fun z ↦ pending p u ends high bases k (f z.1.1) z.1.2 z.2) := by
  rw [pending,beforeRequest]
  split
  · simp only [backed,simulateQ_pure,StateT.run_pure,mean,tsum_prEvent_pure_mul,selectedAt]
  · rw [mean_bind]
    rfl

noncomputable def recordedPrice (p : PublicParameter) (honest : StructuralSite → HashInput)
    (log : SigningLog) (x : HashInput) : ℝ≥0∞ := (recordedFee p honest log (.inr x) : ℝ≥0∞)/2^144

/-- Split the joint cost into direct-query charges and a sum over the leaves
still available for their first signing request. Each leaf is erased when
its request arrives, even if signing fails. -/
theorem risk_le_direct_add_pending {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (honest : StructuralSite → HashInput) (x : OracleComp TranscriptCalls α) (st : DisclosureState)
    (c : HashSpec.QueryCache) (s : Finset LeafIndex)
    (cover : ∀ k, k ∉ (entries st).map (fun z ↦ z.1.leafIndex) → k ∈ s) :
    transcriptRisk p u ends high bases honest x st c ≤
      directSpent p u ends high bases (recordedPrice p honest) x st c +
        ∑ k ∈ s, pending p u ends high bases k x st.depths c := by
  classical
  induction x using OracleComp.inductionOn generalizing st c s with
  | pure a => exact bot_le
  | query_bind t f ih =>
    change transcriptRisk _ _ _ _ _ _ (.queryBind t f) _ _ ≤ directSpent _ _ _ _ _ _ (.queryBind t f) _ _ + _
    rcases t with (n | y) | r
    · rw [transcriptRisk,directSpent]
      have swap (j : LeafIndex) := paid_coin p u ends high bases j n f st.depths c
      change _ ≤ _ + ∑ j ∈ s, pending _ _ _ _ _ j (.queryBind (.inl (.inl n)) f) _ _
      simp_rw [swap]
      rw [← mean_add_sum]
      exact mean_le fun z ↦ ih z.1 st z.2 s cover
    · rw [transcriptRisk,directSpent]
      split
      · exact bot_le
      · rename_i notHit
        have pass : contactAt p u st.depths y = false := Bool.eq_false_iff.mpr notHit
        have swap (j : LeafIndex) := paid_hash p u ends high bases j y f st.depths c pass
        change _ ≤ (_ + _) + ∑ j ∈ s, pending _ _ _ _ _ j (.queryBind (.inl (.inr y)) f) _ _
        simp_rw [swap]
        rw [add_assoc,← mean_add_sum]
        apply add_le_add le_rfl
        exact mean_le fun z ↦ ih z.1 st z.2 s cover
    · let sign := backed (simulateQ (atTable u) (disclosureSign p ends bases r st.depths)) c
      let next (z : (Option Signature × Depths) × HashSpec.QueryCache) : DisclosureState := ⟨z.1.2,st.log ++ [⟨r,z.1.1⟩]⟩
      let rest := s.erase r.leafIndex
      let later (z : (Option Signature × Depths) × HashSpec.QueryCache) :=
        directSpent p u ends high bases (recordedPrice p honest) (f z.1.1) (next z) z.2
      let paid (j : LeafIndex) := pending p u ends high bases j (.queryBind (.inr r) f) st.depths c
      have tailCover (z) : ∀ j, j ∉ (entries (next z)).map (fun w ↦ w.1.leafIndex) → j ∈ rest := by
        intro j free
        simp only [next,entries,List.map_append,List.map_cons,List.map_nil,Rpm.SufCma.logEntry,
          List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at free
        exact Finset.mem_erase.mpr ⟨free.2,cover j free.1⟩
      have more : mean sign (fun z ↦ transcriptRisk p u ends high bases honest (f z.1.1) (next z) z.2) ≤
          mean sign later + ∑ j ∈ rest, paid j := by
        refine (mean_le (fun z ↦ ih z.1.1 (next z) z.2 rest (tailCover z))).trans_eq ?_
        rw [mean_add_sum]
        apply congrArg (_ + ·)
        apply Finset.sum_congr rfl
        intro j mem
        exact (paid_signing p u ends high bases j r f st.depths c).trans
          (ite_eq_right (Finset.ne_of_mem_erase mem).symm) |>.symm
      rw [transcriptRisk,directSpent]
      change selectionCharge p bases r (entries st) c + _ ≤ mean sign later + ∑ j ∈ s, paid j
      refine (add_le_add le_rfl more).trans ?_
      by_cases mem : r.leafIndex ∈ s
      · have used : selectionCharge p bases r (entries st) c ≤ paid r.leafIndex := by
          dsimp only [paid]
          rw [paid_signing,ite_eq_left rfl,selectionCharge]
          split <;> first | exact le_rfl | exact bot_le
        rw [← Finset.add_sum_erase s paid mem]
        exact (add_le_add used le_rfl).trans_eq (by ac_rfl)
      · have notFirst : ¬ (SigningTranscript.NoLeafIndexReused (entries st) ∧ unused r (entries st)) :=
          fun h ↦ mem (cover _ h.2)
        rw [selectionCharge,ite_eq_right notFirst,zero_add]
        exact le_of_eq (by rw [show rest = s from Finset.erase_eq_of_notMem mem])

private theorem before_map {α β : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (k : LeafIndex) (g : α → β)
    (x : OracleComp TranscriptCalls α) (d : Depths) :
    beforeRequest p u ends high bases k (g <$> x) d = beforeRequest p u ends high bases k x d := by
  induction x using OracleComp.inductionOn generalizing d with
  | pure v =>
    rw [map_pure]
    change beforeRequest _ _ _ _ _ _ (.pure (g v)) _ = beforeRequest _ _ _ _ _ _ (.pure v) _
    rw [beforeRequest,beforeRequest]
  | query_bind t f ih =>
    rw [map_bind]
    change beforeRequest _ _ _ _ _ _ (.queryBind t (fun v ↦ g <$> f v)) d =
      beforeRequest _ _ _ _ _ _ (.queryBind t f) d
    rcases t with (n | y) | r
    · rw [beforeRequest,beforeRequest]
      exact congrArg (OracleComp.queryBind (.inl n)) (funext fun v ↦ ih v d)
    · rw [beforeRequest,beforeRequest]
      split
      · rfl
      · exact bind_congr fun v ↦ ih v d
    · rw [beforeRequest,beforeRequest]
      split
      · rfl
      · exact bind_congr fun z ↦ ih z.1 z.2

/-- Run the adversary and its verifier before returning the submitted forgery.
This keeps the verifier's queries in the common backing cache. -/
noncomputable def verifiedCaller (a : HashAdversary) : HashAdversary := fun pk ↦ Prod.fst <$> submitAndVerify a pk

private theorem verified_cost (a : HashAdversary) (q : Nat) (direct : ∀ pk, QueryCostAtMost (a pk) advHashCalls q)
    (pk : PublicKey) : QueryCostAtMost (verifiedCaller a pk) advHashCalls (q+103) :=
  isWeightBound_map _ (submitAndVerify_cost a pk q (direct pk))

private noncomputable abbrev setupDraw (p : PublicParameter) (ends : Ends) :=
  backed (simulateQ backing (endpointTree p ends logLifetime 0)) ∅

private theorem pay_setup (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (t : BaseTable) (k : LeafIndex) (a : HashAdversary) :
    let bases := fun j m ↦ t (j,m)
    mean (setupDraw p ends) (fun z ↦ pending p u ends high bases k
      (submitAndVerify a (PublicKeyFields.toPublicKey ⟨z.1,p⟩)) initialDepths z.2) =
    ∑' z, prefixPoint p u ends high k (verifiedCaller a) t z * selectedAt p k z (bases k) := by
  intro bases
  change _ = mean (backed (firstOnTranscript p u ends high bases k (verifiedCaller a)) ∅) _
  rw [firstOnTranscript,mean_bind]
  apply congrArg (mean _)
  funext z
  rw [pending,verifiedCaller,before_map]

noncomputable def setupDirect (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) :=
  mean (setupDraw p ends) fun z ↦
    let honest := honestInput ((completed z.2).compose (installed p u ends high)) (derivations p u bases)
    directSpent p u ends high bases (recordedPrice p honest) (submitAndVerify a (PublicKeyFields.toPublicKey ⟨z.1,p⟩))
      ⟨initialDepths,[]⟩ z.2

noncomputable def setupRisk (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) :=
  mean (setupDraw p ends) fun z ↦
    let honest := honestInput ((completed z.2).compose (installed p u ends high)) (derivations p u bases)
    transcriptRisk p u ends high bases honest (submitAndVerify a (PublicKeyFields.toPublicKey ⟨z.1,p⟩))
      ⟨initialDepths,[]⟩ z.2

attribute [local irreducible] endpointTree honestInput directSpent transcriptRisk submitAndVerify initialDepths

private theorem setup_split (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (t : BaseTable) (a : HashAdversary) :
    let b := fun j m ↦ t (j,m)
    setupRisk p u ends high b a ≤ setupDirect p u ends high b a +
      ∑ k, ∑' z, prefixPoint p u ends high k (verifiedCaller a) t z * selectedAt p k z (b k) := by
  intro b
  unfold setupRisk setupDirect
  refine (mean_le (x := setupDraw p ends) (fun z ↦ risk_le_direct_add_pending p u ends high b
    (honestInput ((completed z.2).compose (installed p u ends high)) (derivations p u b))
    (submitAndVerify a (PublicKeyFields.toPublicKey ⟨z.1,p⟩)) ⟨initialDepths,[]⟩ z.2 Finset.univ
    (fun k _ ↦ Finset.mem_univ k))).trans_eq ?_
  rw [mean_add_sum]
  apply congrArg (_ + ·)
  exact Finset.sum_congr rfl fun k _ ↦ pay_setup p u ends high t k a

/-- For fixed hidden chain data, averaging the actual joint witness cost over
randomizer bases charges at most two units per occupied first-request address,
in addition to direct charges on this very same stopped run. -/
theorem setupRisk_le_direct_occupancy (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (a : HashAdversary) (q : Nat) (small : q+103 ≤ 2^143)
    (direct : ∀ pk, QueryCostAtMost (a pk) advHashCalls q) :
    (∑ t : BaseTable, setupRisk p u ends high (fun j m ↦ t (j,m)) a) / Fintype.card BaseTable ≤
      (∑ t : BaseTable, setupDirect p u ends high (fun j m ↦ t (j,m)) a) / Fintype.card BaseTable +
        ∑ k, 2 * prefixOccupancy p u ends high k (verifiedCaller a) / 2^144 := by
  refine (ENNReal.div_le_div (Finset.sum_le_sum (s := Finset.univ) (fun t _ ↦ setup_split p u ends high t a)) le_rfl).trans ?_
  simp only [Finset.sum_add_distrib,ENNReal.add_div]
  apply add_le_add le_rfl
  change uniformMean (fun t : BaseTable ↦ ∑ k, _) ≤ _
  rw [uniformMean_sum]
  apply Finset.sum_le_sum
  intro k _
  exact prefixSelection_le p u ends high k (verifiedCaller a) (q+103) small (verified_cost a q direct)

end LeanXmss.ProgrammedChains
end
