module

public import XmssSecurity.Proof.SigningCacheResult
public import XmssSecurity.Proof.StructuralBound
import all XmssSecurity.Proof.StructuralBound
import all XmssSecurity.Proof.SignedPartners
import all XmssSecurity.Proof.FirstRequestSum
import all XmssSecurity.Proof.DisclosureGame
import all XmssSecurity.Proof.VisibleChains
import all XmssSecurity.Proof.StructuralTarget
import all XmssSecurity.Proof.CleanReplay
import all XmssSecurity.Proof.FirstChainContact
import all XmssSecurity.Proof.ProgrammedChains
import all XmssSecurity.Proof.SignedCache

/-!
# Joint collision accounting on a signing transcript

A unique signing log determines both the structural targets and the message
digests already disclosed. The cost of a signing step is the chance of a
partner at selection, charged only on the first request at that leaf.
-/

public section
namespace LeanXmss.ProgrammedChains
open HashSig HashSig.OverPermutation OracleSpec OracleComp Common Common.SufCma
open Verification VerifierWitness DerivationTable RandomizerSelection
open scoped ENNReal BigOperators

abbrev TranscriptCalls := World + (SigningRequest →ₒ Option Signature)
abbrev entries (st : DisclosureState) : SigningLog := st.log.map Rpm.SufCma.logEntry

/-- A winning leaf history with either kind of physical cache witness. -/
def liveHit (p : PublicParameter) (honest : StructuralSite → HashInput) (target : StructuralSite → Digest)
    (log : SigningLog) (c : HashSpec.QueryCache) : Prop :=
  SigningTranscript.NoLeafIndexReused log ∧ (CacheHit p honest target c ∨ SignedPartner p log c)

abbrev unused (r : SigningRequest) (log : SigningLog) : Prop :=
  r.leafIndex ∉ log.map (fun z ↦ z.1.leafIndex)

private theorem nodup_step (r : SigningRequest) (reply : Option Signature) (log : SigningLog) :
    SigningTranscript.NoLeafIndexReused (log ++ [(r,reply)]) ↔ SigningTranscript.NoLeafIndexReused log ∧ unused r log := by
  simp only [SigningTranscript.NoLeafIndexReused,unused,List.map_append,List.map_cons,List.map_nil]
  rw [← List.concat_eq_append,List.nodup_concat,and_comm]

noncomputable def selectionCharge (p : PublicParameter) (bases : LeafIndex → Message → Randomizer)
    (r : SigningRequest) (log : SigningLog) (c : HashSpec.QueryCache) : ℝ≥0∞ := by
  classical exact if SigningTranscript.NoLeafIndexReused log ∧ unused r log then
    selectedMatchProbability p r.leafIndex r.message (bases r.leafIndex r.message) c else 0

theorem signing_live_step (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (bases : LeafIndex → Message → Randomizer) (r : SigningRequest) (depth : Depths) (root : Digest)
    (setup c : HashSpec.QueryCache) (hk : (root,setup) ∈ support ((simulateQ HashSpec.romImpl
      (liftM (endpointTree p ends logLifetime 0) : OracleComp World Digest)).run ∅)) (sub : setup ≤ c)
    (honest : StructuralSite → HashInput) (target : StructuralSite → Digest)
    (log : SigningLog) (reg : Registered p log c) (clean : ¬ liveHit p honest target log c) :
    Pr{let z ← (simulateQ HashSpec.romImpl (simulateQ (atTable u) (disclosureSign p ends bases r depth))).run c}[
      liveHit p honest target (log ++ [(r,z.1.1)]) z.2] ≤ selectionCharge p bases r log c := by
  classical
  unfold selectionCharge
  split
  next first =>
    apply (prEvent_mono _ _ _ (fun z h ↦ h.2)).trans
    apply signing_event_le_selection p u ends bases r depth root setup c hk sub honest target log first.1 reg
    · intro req s old eq
      apply first.2
      exact List.mem_map.mpr ⟨(req,some s),old,eq.symm⟩
    · exact fun hit ↦ clean ⟨first.1,hit⟩
  next reused =>
    exact (prEvent_eq_zero_of_forall_mem_support _ _ (fun z _ h ↦ reused ((nodup_step ..).mp h.1))).le

private theorem hash_live_step (p : PublicParameter) (honest : StructuralSite → HashInput)
    (target : StructuralSite → Digest) (log : SigningLog) (c : HashSpec.QueryCache)
    (reg : Registered p log c) (clean : ¬ liveHit p honest target log c) (t : World.Domain) :
    Pr{let z ← (HashSpec.romImpl t).run c}[liveHit p honest target log z.2] ≤
      (recordedFee p honest log t : ℝ≥0∞)/2^144 := by
  by_cases unique : SigningTranscript.NoLeafIndexReused log
  · refine (prEvent_mono_of_support _ _ _ ?_).trans (recorded_step_le p honest target (registeredDigest p c) log unique c
      (fun h ↦ clean ⟨unique,(recorded_iff p honest target log unique c c reg le_rfl).mp h⟩) t)
    intro z hz hit
    apply (recorded_iff p honest target log unique c z.2 reg ?_).mpr hit.2
    apply le_of_mem_support_run (liftM (World.query t)) c
    simpa only [simulateQ_spec_query] using hz
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ (fun _ _ h ↦ unique h.1)]
    exact bot_le

private noncomputable def mean {α : Type} (x : ProbComp α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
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

noncomputable abbrev backed {α : Type} (x : OracleComp World α) (c : HashSpec.QueryCache) :=
  (simulateQ HashSpec.romImpl x).run c

private noncomputable abbrev hashAction (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (x : HashInput) :=
  simulateQ (fun t ↦ hq t : QueryImpl HashSpec (OracleComp World)) (installed p u ends high x)

/-- Expected charges along one execution stopped at concealed-chain contact.
A direct query pays for an eligible fresh target, and the first signer at a
leaf pays the probability of selecting a digest already partnered in its cache. -/
noncomputable def transcriptRisk {α : Type} (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer)
    (honest : StructuralSite → HashInput) :
    OracleComp (World + (SigningRequest →ₒ Option Signature)) α → DisclosureState → HashSpec.QueryCache → ℝ≥0∞
  | .pure _, _, _ => 0
  | .queryBind (.inl (.inl n)) k, st, c =>
    mean ((HashSpec.romImpl (.inl n)).run c) fun z ↦ transcriptRisk p u ends high bases honest (k z.1) st z.2
  | .queryBind (.inl (.inr x)) k, st, c => if contactAt p u st.depths x then 0 else
    (recordedFee p honest (entries st) (.inr x) : ℝ≥0∞)/2^144 +
      mean (backed (hashAction p u ends high x) c) fun z ↦ transcriptRisk p u ends high bases honest (k z.1) st z.2
  | .queryBind (.inr r) k, st, c => selectionCharge p bases r (entries st) c +
    mean (backed (simulateQ (atTable u) (disclosureSign p ends bases r st.depths)) c) fun z ↦
      transcriptRisk p u ends high bases honest (k z.1.1) ⟨z.1.2,st.log ++ [⟨r,z.1.1⟩]⟩ z.2

private theorem installed_step_le (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (x : HashInput) (honest : StructuralSite → HashInput)
    (target : StructuralSite → Digest) (st : DisclosureState) (c : HashSpec.QueryCache)
    (reg : Registered p (entries st) c) (clean : ¬ liveHit p honest target (entries st) c) :
    Pr{let z ← backed (hashAction p u ends high x) c}[liveHit p honest target (entries st) z.2] ≤
      (recordedFee p honest (entries st) (.inr x) : ℝ≥0∞)/2^144 := by
  by_cases found : ∃ i : Position, chainInput p i.1 i.2.1 i.2.2 (u i) = x
  · obtain ⟨i,rfl⟩ := found
    simp only [backed,hashAction,installed_hit,simulateQ_pure,StateT.run_pure]
    simp [clean]
  · rw [show hashAction p u ends high x = hq (hs := HashSpec) x by
          dsimp only [hashAction]; rw [installed_miss _ _ _ _ _ (not_exists.mp found)]; rfl]
    change Pr{let z ← (simulateQ HashSpec.romImpl (hq (hs := HashSpec) x)).run c}[_] ≤ _
    rw [run_hq,← romImpl_inr_run]
    exact hash_live_step p honest target (entries st) c reg clean (.inr x)

def observedHit {α : Type} (p : PublicParameter) (honest : StructuralSite → HashInput)
    (target : StructuralSite → Digest) (z : Option (α × DisclosureState) × HashSpec.QueryCache) : Prop :=
  match z.1 with
  | some (_,st) => liveHit p honest target (entries st) z.2
  | none => False

attribute [local irreducible] liveHit installed contactAt disclosureSign recordedFee endpointTree

/-- The cache witness at the end of the stopped transcript is bounded by the
expected sum of its direct-query and first-request charges. The induction
carries the same cache and disclosed depths through every signing response. -/
theorem observed_until_le_risk {α : Type} (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (root : Digest)
    (setup : HashSpec.QueryCache) (hk : (root,setup) ∈ support ((simulateQ HashSpec.romImpl
      (liftM (endpointTree p ends logLifetime 0) : OracleComp World Digest)).run ∅))
    (honest : StructuralSite → HashInput) (target : StructuralSite → Digest) (x : OracleComp TranscriptCalls α)
    (st : DisclosureState) (c : HashSpec.QueryCache) (sub : setup ≤ c) (reg : Registered p (entries st) c)
    (clean : ¬ liveHit p honest target (entries st) c) :
    Pr{let z ← backed (installedUntilWith none p u ends high bases true x st (fun v s ↦ pure (some (v,s)))) c}[
      observedHit p honest target z] ≤ transcriptRisk p u ends high bases honest x st c := by
  induction x using OracleComp.inductionOn generalizing st c with
  | pure v =>
    change Pr{let z ← (pure (some (v,st),c) : ProbComp _)}[_] ≤ 0
    simp [observedHit,clean]
  | query_bind t k ih =>
    let doneStep := fun (v : α) (s : DisclosureState) ↦ (pure (some (v,s)) : OracleComp World _)
    let cont := fun (v : TranscriptCalls.Range t) (s : DisclosureState) ↦ installedUntilWith none p u ends high bases true (k v) s doneStep
    change _ ≤ transcriptRisk p u ends high bases honest (.queryBind t k) st c
    rcases t with (coin | x) | req
    · let step := (HashSpec.romImpl (.inl coin)).run c
      change Pr{let z ← backed ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun v ↦ cont v st) c}[_] ≤ _
      rw [backed,simulateQ_bind,simulateQ_spec_query,StateT.run_bind]
      apply le_trans (step_tail step (fun z ↦ backed (cont z.1 st) z.2) (fun z ↦ liveHit p honest target (entries st) z.2) _ 0 (fun z ↦ transcriptRisk p u ends high bases honest (k z.1) st z.2) ?_ ?_) (zero_add _).le
      · change Pr{let z ← (fun w ↦ (w,c)) <$> (liftM (unifSpec.query coin) : ProbComp _)}[liveHit p honest target (entries st) z.2] ≤ 0
        simp [clean]
      · intro z hz safe
        have inc : c ≤ z.2 := le_of_mem_support_run (liftM (World.query (.inl coin))) c (by simpa only [simulateQ_spec_query] using hz)
        exact ih z.1 st z.2 (sub.trans inc) (registered_mono reg inc) safe
    · change Pr{let z ← backed (if true && contactAt p u st.depths x then pure none else
          hashAction p u ends high x >>= fun v ↦ cont v st) c}[_] ≤ _
      rw [transcriptRisk]
      simp only [Bool.true_and]
      split
      · simp [backed,observedHit]
      · rw [backed,simulateQ_bind,StateT.run_bind]
        apply step_tail _ _ (fun z ↦ liveHit p honest target (entries st) z.2)
        · exact installed_step_le p u ends high x honest target st c reg clean
        · intro z hz safe
          have inc := le_of_mem_support_run _ _ hz
          exact ih z.1 st z.2 (sub.trans inc) (registered_mono reg inc) safe
    · let sign := simulateQ (atTable u) (disclosureSign p ends bases req st.depths)
      let next := fun z : Option Signature × Depths ↦ (⟨z.2,st.log ++ [⟨req,z.1⟩]⟩ : DisclosureState)
      change Pr{let z ← backed (sign >>= fun z ↦ cont z.1 (next z)) c}[_] ≤ _
      rw [backed,simulateQ_bind,StateT.run_bind,transcriptRisk]
      apply step_tail _ _ (fun z ↦ liveHit p honest target (entries (next z.1)) z.2)
      · simpa only [next,entries,List.map_append,List.map_cons,List.map_nil,Rpm.SufCma.logEntry] using
          signing_live_step p u ends bases req st.depths root setup c hk sub honest target (entries st) reg clean
      · intro z hz safe
        have inc := le_of_mem_support_run _ _ hz
        apply ih z.1.1 (next z.1) z.2 (sub.trans inc) _ safe
        simpa only [next,entries,List.map_append,List.map_cons,List.map_nil,Rpm.SufCma.logEntry] using
          signing_registers_append p u ends bases req st.depths (entries st) c reg z hz

/-- Joint expected cost on the observed run for a fixed parameter, endpoint
table, high bits and randomizer bases. Setup and hidden predecessors are
sampled in the game before computing the continuation cost. -/
noncomputable def jointRisk (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) : ℝ≥0∞ :=
  mean ($ᵗ (Position → Digest)) fun u ↦
    mean (backed (simulateQ backing (endpointTree p ends logLifetime 0)) ∅) fun z ↦
      let honest := honestInput ((completed z.2).compose (installed p u ends high)) (derivations p u bases)
      let pk := PublicKeyFields.toPublicKey ⟨z.1,p⟩
      transcriptRisk p u ends high bases honest (submitAndVerify a pk) ⟨initialDepths,[]⟩ z.2

/-- The two surviving forgery witnesses share a single cost on the same
stopped execution, with setup-derived reference values fixed at key generation. -/
theorem cleanWitnessPr_le_jointRisk (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (bases : LeafIndex → Message → Randomizer) (a : HashAdversary) :
    cleanWitnessPr p ends high bases a ≤ jointRisk p ends high bases a := by
  unfold cleanWitnessPr jointRisk mean
  rw [OracleComp.prEvent_bind_eq_tsum]
  apply tsum_le_tsum
  intro u
  apply mul_le_mul_right
  rw [prEvent_map,observeClean,simulateQ_bind,StateT.run_bind,OracleComp.prEvent_bind_eq_tsum]
  apply tsum_le_tsum
  rintro ⟨root,setup⟩
  by_cases hk : (root,setup) ∈ support (backed (simulateQ backing (endpointTree p ends logLifetime 0)) ∅)
  · apply mul_le_mul_right
    let pk := PublicKeyFields.toPublicKey ⟨root,p⟩
    let v := derivations p u bases
    let h := (completed setup).compose (installed p u ends high)
    let honest := honestInput h v
    let target := fun s ↦ output h (honest s)
    have registered : Registered p [] setup := by simp [Registered]
    have clean : ¬ liveHit p honest target [] setup := by
      unfold liveHit
      rintro ⟨_,tree | ⟨_,r,s,mem,_⟩⟩
      · exact setup_cache_clean p u ends high bases root setup hk tree
      · exact List.not_mem_nil mem
    refine (prEvent_mono_of_support _ _ (observedHit p honest target) ?_).trans
      (observed_until_le_risk p u ends high bases root setup hk honest target (submitAndVerify a pk)
        ⟨initialDepths,[]⟩ setup le_rfl registered clean)
    rintro ⟨obs,c⟩ tail w
    rcases obs with _ | ⟨⟨f,ok⟩,st⟩
    · contradiction
    obtain ⟨uniq,w⟩ := w
    change liveHit _ _ _ _ _
    unfold liveHit
    refine ⟨uniq,?_⟩
    rcases cleanWitness_cases p u ends high bases c _ f uniq w with tree | pair
    · obtain ⟨d,dec,hit⟩ := tree
      have whole : (some ((f,ok),st),c) ∈ support (backed (observeClean p u ends high bases a) ∅) := by
        rw [backed,observeClean,simulateQ_bind,StateT.run_bind,mem_support_bind_iff]
        exact ⟨(root,setup),hk,tail⟩
      obtain ⟨x,s,w,reach,addr,ne,stored,matchVal⟩ :=
        structuralHit_cached_at_reachable_site p u ends high bases a f ok st c whole d dec hit
      obtain ⟨inp,val⟩ := reference_fixed p u ends high bases root setup c hk (le_of_mem_support_run _ _ tail) s reach
      exact Or.inl ⟨x,s,w,addr,fun eq ↦ ne (eq.trans inp),stored,matchVal.trans val.symm⟩
    · exact Or.inr pair
  · have zero := prEvent_eq_zero_of_not_mem_support _ hk
    change Pr{let z ← backed _ ∅}[z = (root,setup)] * _ ≤ Pr{let z ← backed _ ∅}[z = (root,setup)] * _
    rw [zero,zero_mul,zero_mul]

private theorem recordedFee_le_one (p : PublicParameter) (honest : StructuralSite → HashInput)
    (log : SigningLog) (x : HashInput) : recordedFee p honest log (.inr x) ≤ 1 := by
  rw [recordedFee]
  split <;> decide

/-- Before-signing credits for unrequested leaves, post-signing or structural
targets, and hidden chain probes consume at most two units on each direct
query, even when the adversary changes domains based on past replies. -/
theorem direct_charges_le_two (p : PublicParameter) (honest : StructuralSite → HashInput)
    (log : SigningLog) (available : Finset LeafIndex)
    (unusedLeaves : ∀ k ∈ available, k ∉ log.map (fun z ↦ z.1.leafIndex)) (x : HashInput) :
    2 * (∑ k ∈ available, headerCost (leafHeader p k) (.inr x)) +
      recordedFee p honest log (.inr x) + chainFee p x ≤ 2 := by
  classical
  by_cases prior : ∃ k ∈ available, header x = leafHeader p k
  · obtain ⟨k,mem,head⟩ := prior
    have recZero : recordedFee p honest log (.inr x) = 0 := by
      rw [recordedFee]
      apply ite_eq_right
      rintro (⟨s,site,_⟩ | ⟨req,sig,old,headerEq,_⟩)
      · exact atSite_ne_message_header site k head
      · exact unusedLeaves k mem (List.mem_map.mpr ⟨(req,some sig),old,DerivationTable.header_unique p (headerEq.symm.trans head)⟩)
    have hiddenZero : chainFee p x = 0 := by
      unfold chainFee
      cases eq : decodeProbe p x with
      | none => rfl
      | some pair =>
        obtain ⟨a,v⟩ := pair
        obtain rfl := (decodeProbe_eq_some ..).mp eq
        exact (atSite_ne_message_header (s := .chain a.1 a.2.1 a.2.2) ⟨header_thInput ..,v,rfl⟩ k head).elim
    have room : ∑ j ∈ available, headerCost (leafHeader p j) (.inr x) ≤ 1 := DerivationTable.fee_sum p available (.inr x)
    omega
  · have z : (∑ k ∈ available, headerCost (leafHeader p k) (.inr x)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ ite_eq_right (fun head ↦ prior ⟨k,hk,head⟩)
    have recBound := recordedFee_le_one p honest log x
    have chainBound := chainFee_le p x
    omega

/-- The verifier's joint structural, signed-digest and hidden-chain charge
is at most 172 units on every path. It never precedes a new signing request. -/
theorem verify_joint_charges (pk : PublicKeyFields) (m : Message) (sig : SignatureFields)
    (honest : StructuralSite → HashInput) (log : SigningLog) :
    QueryCostAtMost (spec := HashSpec) (verifyWithHash (m := OracleComp HashSpec) pk m sig)
      (fun x ↦ recordedFee pk.parameter honest log (.inr x) + chainFee pk.parameter x) 172 := by
  apply verifyWithHash_prices _ 1 2 1 1
  intro d xs
  have one := recordedFee_le_one pk.parameter honest log (thInput pk.parameter (hashDomainFields d) xs)
  have chain := chainFee_domain pk.parameter d xs
  cases d <;> simp only [domainPrice] at * <;> omega

end LeanXmss.ProgrammedChains
end
