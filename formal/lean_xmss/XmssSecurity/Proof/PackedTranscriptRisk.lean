module

public import XmssSecurity.Proof.PackedSigningTransition
public import XmssSecurity.Proof.PackedPartnerBound
import all XmssSecurity.Proof.PackedReplay
import all XmssSecurity.Proof.FirstChainContact
import all XmssSecurity.Proof.PackedRecordedHit
import all XmssSecurity.Proof.PackedSigningTransition
import all XmssSecurity.Proof.ConsistentQueryBound
import all Common.WithHash

/-! # Expected charges along the stopped packed signing transcript -/

public section
namespace XmssSecurity.Bridge.PackedAccounting
open Common Common.SufCma OracleComp OracleSpec LeanXmss.ProgrammedChains LeanXmss.VerifierWitness PackedSelection
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
abbrev TranscriptCalls := OracleWorld + SigningSpec
abbrev entries (st : DisclosureState) : PackedLog := st.log

/-- A winning leaf history with either kind of physical cache witness. -/
def liveHit (p root : PublicParameter) (honest : StructuralSite → HashInput) (target : StructuralSite → Digest)
    (log : PackedLog) (c : HashSpec.QueryCache) : Prop :=
  SigningTranscript.Valid log ∧ (CacheHit p honest target c ∨ PackedSignedPartner p root log c)

abbrev unused (r : SignRequest) (log : PackedLog) : Prop :=
  r.leafIndex ∉ log.map (fun z ↦ z.1.leafIndex)

private theorem nodup_step (r : SignRequest) (reply : Option Signature) (log : PackedLog) :
    SigningTranscript.Valid (log ++ [⟨r,reply⟩]) ↔ SigningTranscript.Valid log ∧ unused r log := by
  simp only [SigningTranscript.Valid,unused,List.map_append,List.map_cons,List.map_nil]
  rw [← List.concat_eq_append,List.nodup_concat,and_comm]

noncomputable def selectionCharge (p : PublicParameter) (ctx : SigningContext)
    (r : SignRequest) (log : PackedLog) (c : HashSpec.QueryCache) : ℝ≥0∞ := by
  classical exact if SigningTranscript.Valid log ∧ unused r log then
    selectedMatchProbability p ctx.root r.leafIndex r.message (ctx.bases r.leafIndex r.message) c else 0

theorem signing_live_step (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (ctx : SigningContext) (r : SignRequest) (depth : Depths) (c : HashSpec.QueryCache)
    (honest : StructuralSite → HashInput) (target : StructuralSite → Digest)
    (log : PackedLog) (reg : Registered p ctx.root log c) (clean : ¬ liveHit p ctx.root honest target log c) :
    Pr{let z ← (simulateQ HashSpec.romImpl (signerStep p u ends ctx r depth)).run c}[
      liveHit p ctx.root honest target (log ++ [⟨r,z.1.1⟩]) z.2] ≤ selectionCharge p ctx r log c := by
  classical
  unfold selectionCharge
  split
  next first =>
    apply (prEvent_mono _ _ _ (fun z h ↦ h.2)).trans
    apply signing_event_le_selection p u ends ctx r depth c honest target log first.1 reg
    · intro req s old eq
      apply first.2
      exact List.mem_map.mpr ⟨⟨req,some s⟩,old,eq.symm⟩
    · exact fun hit ↦ clean ⟨first.1,hit⟩
  next reused =>
    exact (prEvent_eq_zero_of_forall_mem_support _ _ (fun z _ h ↦ reused ((nodup_step ..).mp h.1))).le

private theorem hash_live_step (p root : PublicParameter) (honest : StructuralSite → HashInput)
    (target : StructuralSite → Digest) (log : PackedLog) (c : HashSpec.QueryCache)
    (reg : Registered p root log c) (clean : ¬ liveHit p root honest target log c) (t : OracleWorld.Domain) :
    Pr{let z ← (HashSpec.romImpl t).run c}[liveHit p root honest target log z.2] ≤
      (recordedFee p root honest log t : ℝ≥0∞)/2^144 := by
  by_cases unique : SigningTranscript.Valid log
  · refine (prEvent_mono_of_support _ _ _ ?_).trans (recorded_step_le p root honest target (registeredDigest p root c) log unique c
      (fun h ↦ clean ⟨unique,(recorded_iff p root honest target log unique c c reg le_rfl).mp h⟩) t)
    intro z hz hit
    apply (recorded_iff p root honest target log unique c z.2 reg ?_).mpr hit.2
    apply le_of_mem_support_run (liftM (OracleWorld.query t)) c
    simpa only [simulateQ_spec_query] using hz
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ (fun _ _ h ↦ unique h.1)]
    exact bot_le

noncomputable def mean {α : Type} (x : ProbComp α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' z, Pr{let w ← x}[w = z] * f z

private theorem step_tail {α β : Type} (step : ProbComp α) (tail : α → ProbComp β)
    (bad : α → Prop) (event : β → Prop) (charge : ℝ≥0∞) (future : α → ℝ≥0∞)
    (now : Pr{let z ← step}[bad z] ≤ charge)
    (later : ∀ z ∈ support step, ¬ bad z → Pr{let w ← tail z}[event w] ≤ future z) :
    Pr{let w ← step >>= tail}[event w] ≤ charge + mean step future := by
  classical
  refine le_trans ?_ (add_le_add now le_rfl)
  rw [OracleComp.prEvent_bind_eq_tsum,OracleComp.prEvent_eq_tsum_ite step bad,mean,← tsum_add]
  apply tsum_le_tsum
  intro z
  dsimp only
  by_cases hit : bad z
  · rw [ite_eq_left hit]
    exact (mul_le_of_le_one_right' (prEvent_le_one _)).trans le_self_add
  · rw [ite_eq_right hit,zero_add]
    by_cases hz : z ∈ support step
    · exact mul_le_mul_right (later z hz hit) _
    · simp only [prEvent_eq_zero_of_not_mem_support _ hz,zero_mul,le_refl]

noncomputable abbrev backed {α : Type} (x : OracleComp OracleWorld α) (c : HashSpec.QueryCache) :=
  (simulateQ HashSpec.romImpl x).run c

private noncomputable abbrev hashAction (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (x : HashInput) :=
  simulateQ (backing : QueryImpl HashSpec (OracleComp OracleWorld)) (installed p u ends high x)

/-- Expected charges along one execution stopped at concealed-chain contact.
A direct query pays for an eligible fresh target, and the first signer at a
leaf pays the probability of selecting a digest already partnered in its cache. -/
noncomputable def transcriptRisk {α : Type} (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (ctx : SigningContext)
    (honest : StructuralSite → HashInput) :
    OracleComp (OracleWorld + SigningSpec) α → DisclosureState → HashSpec.QueryCache → ℝ≥0∞
  | .pure _, _, _ => 0
  | .queryBind (.inl (.inl n)) k, st, c =>
    mean ((HashSpec.romImpl (.inl n)).run c) fun z ↦ transcriptRisk p u ends high ctx honest (k z.1) st z.2
  | .queryBind (.inl (.inr x)) k, st, c => if contactAt p u st.depths x then 0 else
    (recordedFee p ctx.root honest (entries st) (.inr x) : ℝ≥0∞)/2^144 +
      mean (backed (hashAction p u ends high x) c) fun z ↦ transcriptRisk p u ends high ctx honest (k z.1) st z.2
  | .queryBind (.inr r) k, st, c => selectionCharge p ctx r (entries st) c +
    mean (backed (signerStep p u ends ctx r st.depths) c) fun z ↦
      transcriptRisk p u ends high ctx honest (k z.1.1) ⟨z.1.2,st.log ++ [⟨r,z.1.1⟩]⟩ z.2

private theorem installed_step_le (p root : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (x : HashInput) (honest : StructuralSite → HashInput)
    (target : StructuralSite → Digest) (st : DisclosureState) (c : HashSpec.QueryCache)
    (reg : Registered p root (entries st) c) (clean : ¬ liveHit p root honest target (entries st) c) :
    Pr{let z ← backed (hashAction p u ends high x) c}[liveHit p root honest target (entries st) z.2] ≤
      (recordedFee p root honest (entries st) (.inr x) : ℝ≥0∞)/2^144 := by
  by_cases found : ∃ i : Position, chainInput p i.1 i.2.1 i.2.2 (u i) = x
  · obtain ⟨i,rfl⟩ := found
    simp only [backed,hashAction,installed_hit,simulateQ_pure,StateT.run_pure]
    simp [clean]
  · rw [show hashAction p u ends high x = hq (hs := HashSpec) x by
          dsimp only [hashAction]; rw [installed_miss _ _ _ _ _ (not_exists.mp found)]; rfl]
    change Pr{let z ← (simulateQ HashSpec.romImpl (hq (hs := HashSpec) x)).run c}[_] ≤ _
    rw [run_hq,← romImpl_inr_run]
    exact hash_live_step p root honest target (entries st) c reg clean (.inr x)

def observedHit {α : Type} (p root : PublicParameter) (honest : StructuralSite → HashInput)
    (target : StructuralSite → Digest) (z : Option (α × DisclosureState) × HashSpec.QueryCache) : Prop :=
  match z.1 with
  | some (_,st) => liveHit p root honest target (entries st) z.2
  | none => False

attribute [local irreducible] liveHit recordedFee

private theorem step_allowance {α β : Type} (step : ProbComp α) (tail : α → ProbComp β)
    (bad : α → Prop) (event : β → Prop) (limit charge : ℝ≥0∞) (future : α → ℝ≥0∞)
    (now : Pr{let z ← step}[bad z] ≤ charge)
    (later : ∀ z ∈ support step, ¬ bad z → Pr{let w ← tail z}[event w] ≤ limit + future z) :
    Pr{let w ← step >>= tail}[event w] ≤ limit + (charge + mean step future) := by
  refine (step_tail _ _ _ _ _ _ now later).trans_eq ?_
  simp only [mean,mul_add,tsum_add,ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]
  rw [add_left_comm]

/-- All signing and direct-query charges of the prefix are added to a bound that
holds for a clean registered state at submission. -/
theorem prefix_with_allowance {α β : Type} (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (ctx : SigningContext)
    (honest : StructuralSite → HashInput) (target : StructuralSite → Digest)
    (x : OracleComp TranscriptCalls α) (st : DisclosureState) (c : HashSpec.QueryCache)
    (doneStep : α → DisclosureState → OracleComp World (Option β))
    (event : Option β × HashSpec.QueryCache → Prop) (halted : ∀ last, ¬ event (none,last))
    (limit : ℝ≥0∞)
    (done_bound : ∀ v s last, Registered p ctx.root (entries s) last →
      ¬ liveHit p ctx.root honest target (entries s) last →
      Pr{let z ← backed (doneStep v s) last}[event z] ≤ limit)
    (reg : Registered p ctx.root (entries st) c)
    (clean : ¬ liveHit p ctx.root honest target (entries st) c) :
    Pr{let z ← backed (installedUntilWith none p u ends high ctx true x st doneStep) c}[event z] ≤
      limit + transcriptRisk p u ends high ctx honest x st c := by
  induction x using OracleComp.inductionOn generalizing st c with
  | pure v => exact (done_bound v st c reg clean).trans le_self_add
  | query_bind t k ih =>
    let cont := fun (v : TranscriptCalls.Range t) (s : DisclosureState) ↦ installedUntilWith none p u ends high ctx true (k v) s doneStep
    change _ ≤ limit + transcriptRisk p u ends high ctx honest (.queryBind t k) st c
    rcases t with (coin | x) | req
    · let step := (HashSpec.romImpl (.inl coin)).run c
      change Pr{let z ← backed ((liftM (OracleWorld.query (.inl coin)) : OracleComp OracleWorld _) >>= fun v ↦ cont v st) c}[_] ≤ _
      rw [backed,simulateQ_bind,simulateQ_spec_query,StateT.run_bind]
      apply le_trans (step_allowance step (fun z ↦ backed (cont z.1 st) z.2) (fun z ↦ liveHit p ctx.root honest target (entries st) z.2) _ limit 0 (fun z ↦ transcriptRisk p u ends high ctx honest (k z.1) st z.2) ?_ ?_) (by rw [zero_add]; rfl)
      · change Pr{let z ← (fun w ↦ (w,c)) <$> (liftM (unifSpec.query coin) : ProbComp _)}[liveHit p ctx.root honest target (entries st) z.2] ≤ 0
        simp [clean]
      · intro z hz safe
        have inc : c ≤ z.2 := le_of_mem_support_run (liftM (OracleWorld.query (.inl coin))) c (by simpa only [simulateQ_spec_query] using hz)
        exact ih z.1 st z.2 (registered_mono reg inc) safe
    · change Pr{let z ← backed (if true && contactAt p u st.depths x then pure none else
          hashAction p u ends high x >>= fun v ↦ cont v st) c}[_] ≤ _
      rw [transcriptRisk]
      simp only [Bool.true_and]
      split
      · simp [backed,halted]
      · rw [backed,simulateQ_bind,StateT.run_bind]
        apply step_allowance _ _ (fun z ↦ liveHit p ctx.root honest target (entries st) z.2)
        · exact installed_step_le p ctx.root u ends high x honest target st c reg clean
        · intro z hz safe
          have inc := le_of_mem_support_run _ _ hz
          exact ih z.1 st z.2 (registered_mono reg inc) safe
    · let sign := signerStep p u ends ctx req st.depths
      let next := fun z : Option Signature × Depths ↦ (⟨z.2,st.log ++ [⟨req,z.1⟩]⟩ : DisclosureState)
      change Pr{let z ← backed (sign >>= fun z ↦ cont z.1 (next z)) c}[_] ≤ _
      rw [backed,simulateQ_bind,StateT.run_bind,transcriptRisk]
      apply step_allowance _ _ (fun z ↦ liveHit p ctx.root honest target (entries (next z.1)) z.2)
      · simpa only [next,entries] using
          signing_live_step p u ends ctx req st.depths c honest target (entries st) reg clean
      · intro z hz safe
        apply ih z.1.1 (next z.1) z.2 _ safe
        simpa only [next,entries] using
          signing_registers_append p u ends ctx req st.depths (entries st) c reg z hz

/-- The cache witness at the end of the stopped transcript is bounded by the
expected sum of its direct-query and first-request charges. The induction
carries the same cache and disclosed depths through every signing response. -/
theorem observed_until_le_risk {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (ctx : SigningContext)
    (honest : StructuralSite → HashInput) (target : StructuralSite → Digest) (x : OracleComp TranscriptCalls α)
    (st : DisclosureState) (c : HashSpec.QueryCache) (reg : Registered p ctx.root (entries st) c)
    (clean : ¬ liveHit p ctx.root honest target (entries st) c) :
    Pr{let z ← backed (installedUntilWith none p u ends high ctx true x st (fun v s ↦ pure (some (v,s)))) c}[
      observedHit p ctx.root honest target z] ≤ transcriptRisk p u ends high ctx honest x st c := by
  refine (prefix_with_allowance p u ends high ctx honest target x st c _ _ (fun _ => id) 0 ?_ reg clean).trans_eq (zero_add _)
  intro v s last _ safe
  simp [backed,observedHit,safe]

end XmssSecurity.Bridge.PackedAccounting
end
