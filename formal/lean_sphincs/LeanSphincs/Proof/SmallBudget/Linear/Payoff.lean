module

public import LeanSphincs.Proof.SmallBudget.Linear.Start
public import LeanSphincs.Proof.SmallBudget.Linear.Run

@[expose] public section

/-! The refined events of a final state against the payoff of the linear potential. For any table extending the
exposed coordinates, a first-order hit or a correct guess is a hit of the targeting, the WOTS events are WOTS
events of the state, and a FORS contact is a payoff event (no guess record) or a recorded contact. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.PotentialA

variable [Params]

open Concrete Completeness _root_.leanSphincs.Security.Graph HiddenGraph HiddenDebt HiddenBridge HiddenCost HiddenReveal EncodingCode
  TargetAssignment

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable
attribute [local irreducible] ReferenceChoice.selection encodingAttemptLimit


section Prepared

variable (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
  (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining))

include hprepared in
theorem prepared_origin (input : HashInput) (answer : HashOutput) (hcache : prepared.2 input = some answer) :
    (∃ position : Position, ¬IsRowPosition position ∧
      ∃ payload, input = tweakableHashInput (truncateHash keyOutput) position.domain payload) ∨
    ∃ (key : OtsKey) (counter : Counter), input = Wots.encodingInput (truncateHash keyOutput) key.1 key.2.1
        key.2.2 (keyMessages (sampleData keyOutput fixed highs remaining) key) counter ∧
      (TargetSum.decodeOutput answer = none ∨
        TargetSum.decodeOutput answer = some (preparedWord prepared.1 key)) := by
  obtain ⟨f, hf⟩ := QueryCache.exists_agreesWithFn prepared.2
  have hsearch := (preparation_support _ _ _ prepared hprepared f hf).2
  rcases Graph.hash_cache_origin _ _ prepared.1 prepared.2 hprepared f hf input answer hcache with
    hstruct | hquery
  · left
    obtain ⟨position, hmem, rfl⟩ : ∃ position ∈ graphOrder (structActive),
        input = canonicalGraphInput (truncateHash keyOutput)
          (GraphCorrectness.materialOts (splitMaterial keyOutput highs remaining fixed))
          (GraphCorrectness.materialFts (splitMaterial keyOutput highs remaining fixed)) position
          (Assembly.labelsOf (splitMaterial keyOutput highs remaining fixed)
            (splitAnswers highs remaining fixed)) := by
      by_contra hno
      push Not at hno
      have hnone := programGraphCache_empty_none (truncateHash keyOutput)
        (GraphCorrectness.materialOts (splitMaterial keyOutput highs remaining fixed))
        (GraphCorrectness.materialFts (splitMaterial keyOutput highs remaining fixed))
        (Assembly.labelsOf (splitMaterial keyOutput highs remaining fixed) (splitAnswers highs remaining fixed))
        _ input hno
      unfold structCache at hstruct
      rw [splitMaterial_parameter, hnone] at hstruct
      cases hstruct
    exact ⟨position, ((mem_graphOrder _ _).mp hmem).2.1, _, rfl⟩
  · right
    have hquery' : input ∈ queriedInputs f (Concrete.sequenceFin fun lay : Layer =>
        Concrete.sequenceFin fun tree : TreeIndex => Concrete.sequenceFin fun leaf : LeafIndex =>
          ReferenceChoice.search (truncateHash keyOutput) lay tree leaf
            (keyMessages (sampleData keyOutput fixed highs remaining) (lay, tree, leaf))
            encodingAttemptLimit 0) := by
      unfold searchAll at hquery
      rw [queriedInputs_bind, queriedInputs_pure, List.append_nil] at hquery
      exact hquery
    obtain ⟨lay, h1⟩ := queriedInputs_sequenceFin_mem f _ hquery'
    obtain ⟨tree, h2⟩ := queriedInputs_sequenceFin_mem f _ h1
    obtain ⟨leaf, hleaf⟩ := queriedInputs_sequenceFin_mem f _ h2
    obtain ⟨counter, rfl, hcase⟩ := ReferenceChoice.search_query_classification f _ lay tree leaf _
      encodingAttemptLimit 0 _ hleaf
    refine ⟨(lay, tree, leaf), counter, rfl, ?_⟩
    have hanswer : f (Wots.encodingInput (truncateHash keyOutput) lay tree leaf
        (keyMessages (sampleData keyOutput fixed highs remaining) (lay, tree, leaf)) counter) = answer :=
      hf hcache
    rcases hcase with hnone | hsome
    · left
      rw [← hanswer]
      simpa only [encode, evalWithAnswerFn_bind, eval_oracleHash, evalWithAnswerFn_pure, Wots.encodingInput]
        using hnone
    · right
      cases hfe : Prefix.firstEncoding f (truncateHash keyOutput) lay tree leaf
          (keyMessages (sampleData keyOutput fixed highs remaining) (lay, tree, leaf)) encodingAttemptLimit 0 with
      | none =>
          rw [hfe] at hsome
          cases hsome
      | some pair =>
          rw [hfe, Option.map_some, Option.some.injEq] at hsome
          have hctr := (Wots.encodingInput_injective _ _ _ _ hsome).2
          have hsound := ReferenceChoice.firstEncoding_sound f _ lay tree leaf _ encodingAttemptLimit 0
            pair.1 pair.2 hfe
          have hdec := Wots.decode_of_encode f _ lay tree leaf _ pair.1 pair.2 hsound
          rw [hctr, hanswer] at hdec
          have hw : preparedWord prepared.1 (lay, tree, leaf) = pair.2 := by
            unfold preparedWord
            rw [← hsearch (lay, tree, leaf), hfe]
            rfl
          rw [hw]
          exact hdec

theorem position_domain_chain {position : Position} {lay : Layer} {tree : TreeIndex} {leaf : LeafIndex}
    {chain : ChainIndex} {step : ChainStep} (h : position.domain = .chain lay tree leaf chain step) :
    IsRowPosition position := by
  cases position <;> simp [Position.domain] at h
  trivial

theorem position_domain_fleaf {position : Position} {index : Index} {κ : FTree} {leaf : FLeaf}
    (h : position.domain = .forsLeaf index κ leaf) : IsRowPosition position := by
  cases position <;> simp [Position.domain] at h
  trivial

theorem position_domain_enc {position : Position} {lay : Layer} {tree : TreeIndex} {leaf : LeafIndex}
    (h : position.domain = .encoding lay tree leaf) : False := by
  cases position <;> simp [Position.domain] at h

include hprepared in
theorem prepared_not_chain {l : OtsKey} {i : ChainIndex} {st : ChainStep} {v : Digest} {a : HashOutput}
    (h : prepared.2 (chainInput (truncateHash keyOutput) l i st v) = some a) : False := by
  rcases prepared_origin keyOutput fixed highs remaining prepared hprepared _ a h with
    ⟨position, hrow, payload, heq⟩ | ⟨leaf, counter, heq, -⟩
  · exact hrow (position_domain_chain (domain_eq_of_input heq trivial (Position.domain_inRange _)).1.symm)
  · exact chainInput_ne_enc heq

include hprepared in
theorem prepared_not_fleaf {f : FIn} {a : HashOutput}
    (h : prepared.2 (f.input (truncateHash keyOutput)) = some a) : False := by
  rcases prepared_origin keyOutput fixed highs remaining prepared hprepared _ a h with
    ⟨position, hrow, payload, heq⟩ | ⟨leaf', counter, heq, -⟩
  · exact hrow (position_domain_fleaf (domain_eq_of_input heq trivial (Position.domain_inRange _)).1.symm)
  · exact enc_ne_fleaf heq.symm

include hprepared in
theorem prepared_no_marker {l : OtsKey} {msg : HashInput} {ctr : Counter} {a : HashOutput} {i : ChainIndex}
    (h : prepared.2 (Wots.encodingInput (truncateHash keyOutput) l.1 l.2.1 l.2.2 msg ctr) = some a)
    {word : Encoding} (hword : word ∈ unitNeighbors (preparedWord prepared.1 l) i)
    (hdec : TargetSum.decodeOutput a = some word) : False := by
  have hne := (mem_unitNeighbors.1 hword).ne
  rcases prepared_origin keyOutput fixed highs remaining prepared hprepared _ a h with
    ⟨position, -, payload, heq⟩ | ⟨leaf, counter, heq, hcase⟩
  · exact position_domain_enc (domain_eq_of_input heq trivial (Position.domain_inRange _)).1.symm
  · obtain ⟨rfl, -, -⟩ := enc_inj heq
    rcases hcase with hnone | hsome
    · rw [hdec] at hnone
      cases hnone
    · rw [hdec, Option.some.injEq] at hsome
      exact hne hsome

end Prepared

section Events

variable (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
  (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining))
  (known : Knowledge Coordinate) (ρ : ℝ) (s : St)
  (hinv : (ctxA keyOutput fixed highs remaining prepared known ρ).Inv s)
  (T : Coordinate → Digest) (hT : tableExtending s.known T = T)

/-- A FORS contact carrying its guess record, at a given leaf. -/
def RecordedContactAt (K : Ctx) (index : Index) (κ : FTree) (leaf : FLeaf) : Prop :=
  ∃ v, K.FCT T s ⟨index, κ, leaf, v⟩ ∧ Ctx.Recd s ⟨index, κ, leaf, v⟩

/-- Two related FORS contacts that both carry their guess record. -/
def RecordedPair (K : Ctx) : Prop :=
  ∃ f g : FIn, f.Rel g ∧ K.FCT T s f ∧ Ctx.Recd s f ∧ K.FCT T s g ∧ Ctx.Recd s g

include hinv hT in
theorem anchor_value {c : Coordinate}
    (hc : (ctxA keyOutput fixed highs remaining prepared known ρ).Anchor c) :
    T c = (ctxA keyOutput fixed highs remaining prepared known ρ).F c := by
  have hag := (ForsPotential.agrees_iff_extending _ T).2 hT
  exact hag c _ (hinv.anchored c hc)

theorem initial_none_of_not {x : HashInput} (h : ∀ a, prepared.2 x = some a → False) : prepared.2 x = none := by
  cases hx : prepared.2 x with
  | none => rfl
  | some a => exact (h a hx).elim

include hprepared hinv hT in
theorem hit_of_bad
    (hfix : tableExtending (knownOf fixed) T = T)
    (hbad : CacheMatch.Bad (targetsA (truncateHash keyOutput) prepared.1
      (compTable keyOutput fixed highs remaining T prepared.1)) s.cache) :
    Hit (ctxA keyOutput fixed highs remaining prepared known ρ).tg prepared.2 T s := by
  obtain ⟨input, answer, hcache, hmem, haccepted⟩ := hbad
  unfold targetsA at hmem
  split_ifs at hmem with hsec
  · exact absurd hmem (Finset.notMem_empty _)
  have hag := (ForsPotential.agrees_iff_extending _ T).2 hT
  cases hinit : prepared.2 input with
  | some old =>
      exfalso
      have hsame := hinv.prepared input old hinit
      rw [hcache, Option.some.injEq] at hsame
      subst hsame
      exact prepared_clean keyOutput fixed highs remaining prepared hprepared T input answer hinit
        haccepted hmem
  | none =>
      have hkind : (ctxA keyOutput fixed highs remaining prepared known ρ).tg.kind input =
          (sampleTargeting keyOutput fixed highs remaining prepared.1).kind input := ite_eq_right hsec
      rcases target_kind keyOutput fixed highs remaining T hfix prepared.1 input _ hmem with
        hfixed | ⟨coordinate, hhidden, hvalue⟩
      · exact Or.inl (Or.inl ⟨input, answer, _, hcache, hinit, hkind.trans hfixed, rfl⟩)
      · exact hit_of_debt hag coordinate (Or.inr ⟨input, answer, hcache, hinit, hkind.trans hhidden, hvalue⟩)

include hT in
theorem hit_of_correctGuess (h : CorrectGuess T s) :
    Hit (ctxA keyOutput fixed highs remaining prepared known ρ).tg prepared.2 T s := by
  have hag := (ForsPotential.agrees_iff_extending _ T).2 hT
  obtain ⟨guess, hguess, hcorrect⟩ := h
  refine hit_of_debt hag guess.1 (Or.inl ?_)
  change (guess.1, T guess.1) ∈ s.guesses
  rw [hcorrect]
  exact hguess

include hprepared hinv hT in
theorem wotsBad_of_event (h : WotsEvent (truncateHash keyOutput) prepared.1 T s.cache) :
    (ctxA keyOutput fixed highs remaining prepared known ρ).WotsBad s := by
  set K := ctxA keyOutput fixed highs remaining prepared known ρ with hK
  obtain ⟨leaf, hl, hev⟩ := h
  have hfront : ∀ chain, frontierValue prepared.1 T leaf chain = K.front leaf chain := fun chain =>
    anchor_value keyOutput fixed highs remaining prepared known ρ s hinv T hT ⟨hl, le_rfl⟩
  have hchain : ∀ (chain : ChainIndex) (st : ChainStep) (v : Digest) (a : HashOutput),
      s.cache (chainInput (truncateHash keyOutput) leaf chain st v) = some a →
      K.Fr s (chainInput K.p leaf chain st v) a := fun chain st v a hc =>
    ⟨hc, initial_none_of_not prepared (fun a' h => prepared_not_chain keyOutput fixed highs remaining
      prepared hprepared h)⟩
  have hcontact : ∀ chain, ContactAt (truncateHash keyOutput) prepared.1 T s.cache leaf chain →
      (K.ContactB s leaf chain).Nonempty := by
    rintro chain ⟨step, payload, answer, hstep, -, hc, hv⟩
    exact ⟨payload, _, answer, ⟨step, hstep, rfl⟩, hchain chain step payload answer hc, hv.trans (hfront chain)⟩
  have hmarker : ∀ chain, MarkerAt (truncateHash keyOutput) prepared.1 s.cache leaf chain →
      K.Marker s leaf chain := by
    rintro chain ⟨message, counter, answer, candidate, hmlen, hc, hdec, hnb⟩
    have hm : truncateHash answer ∈ K.markSet leaf chain :=
      mem_decodingDigests_of_decode (mem_unitNeighbors.2 hnb) hdec
    refine ⟨message, counter, answer, hmlen, ⟨hc, initial_none_of_not prepared fun a' h' => ?_⟩, hm⟩
    have hsame := hinv.prepared _ a' h'
    have hc' : s.cache (Wots.encodingInput K.p leaf.1 leaf.2.1 leaf.2.2 message counter) = some answer := hc
    rw [hc', Option.some.injEq] at hsame
    subst hsame
    exact prepared_no_marker keyOutput fixed highs remaining prepared hprepared h'
      (mem_unitNeighbors.2 hnb) hdec
  refine ⟨leaf, hl, ?_⟩
  rcases hev with ⟨chain, first, second, payload, answer, answer', hfs, hsw, hc1, hc2, hv⟩ |
    ⟨chain, hc, hm⟩ | ⟨chain, chain', hne, hc, hc'⟩
  · refine Or.inl ⟨chain, truncateHash answer, ?_, ?_⟩
    · exact ⟨_, answer', ⟨second, hsw, rfl⟩, hchain chain second _ answer' hc2, hv.trans (hfront chain)⟩
    · have hw : (K.w leaf chain).val = (preparedWord prepared.1 leaf chain).val := rfl
      exact ⟨_, answer, ⟨first, payload, by omega, rfl⟩, hchain chain first payload answer hc1, rfl⟩
  · exact Or.inr (Or.inl ⟨chain, hcontact chain hc, hmarker chain hm⟩)
  · exact Or.inr (Or.inr ⟨chain, chain', hne, hcontact chain hc, hcontact chain' hc'⟩)

include hprepared in
theorem fContact_of_at {index : Index} {κ : FTree} {leaf : FLeaf}
    (h : FContactAt (truncateHash keyOutput) T s.cache index κ leaf) :
    ∃ v, (ctxA keyOutput fixed highs remaining prepared known ρ).FCT T s ⟨index, κ, leaf, v⟩ := by
  obtain ⟨payload, answer, -, hc, hv⟩ := h
  exact ⟨payload, answer, ⟨hc, initial_none_of_not prepared fun a' h' =>
    prepared_not_fleaf keyOutput fixed highs remaining prepared hprepared (f := ⟨_, _, _, _⟩) h'⟩, hv⟩

include hprepared in
theorem twoFors_of_contacts (h : TwoForsContacts (truncateHash keyOutput) T s.cache) :
    ∃ f g, f.Rel g ∧ (ctxA keyOutput fixed highs remaining prepared known ρ).FCT T s f ∧
      (ctxA keyOutput fixed highs remaining prepared known ρ).FCT T s g := by
  obtain ⟨index, κ, leaf, κ', leaf', hne, hc, hc'⟩ := h
  obtain ⟨v, hf⟩ := fContact_of_at keyOutput fixed highs remaining prepared hprepared known ρ s T hc
  obtain ⟨v', hf'⟩ := fContact_of_at keyOutput fixed highs remaining prepared hprepared known ρ s T hc'
  exact ⟨⟨index, κ, leaf, v⟩, ⟨index, κ', leaf', v'⟩, ⟨rfl, hne⟩, hf, hf'⟩

include hprepared in
theorem fContactAt_split {index : Index} {κ : FTree} {leaf : FLeaf}
    (h : FContactAt (truncateHash keyOutput) T s.cache index κ leaf) :
    (∃ f, (ctxA keyOutput fixed highs remaining prepared known ρ).FCT T s f ∧ ¬Ctx.Recd s f) ∨
      RecordedContactAt s T (ctxA keyOutput fixed highs remaining prepared known ρ) index κ leaf := by
  obtain ⟨v, hf⟩ := fContact_of_at keyOutput fixed highs remaining prepared hprepared known ρ s T h
  by_cases hg : Ctx.Recd s ⟨index, κ, leaf, v⟩
  · exact Or.inr ⟨v, hf, hg⟩
  · exact Or.inl ⟨_, hf, hg⟩

include hprepared in
theorem revealedContact_split (reveals : List Coordinate)
    (h : RevealedContact (truncateHash keyOutput) T s.cache reveals) :
    (∃ f, (ctxA keyOutput fixed highs remaining prepared known ρ).FCT T s f ∧ ¬Ctx.Recd s f) ∨
      ∃ index κ leaf, Coordinate.fors index κ leaf 0 ∈ reveals ∧
        RecordedContactAt s T (ctxA keyOutput fixed highs remaining prepared known ρ) index κ leaf := by
  obtain ⟨index, κ, leaf, hrev, hc⟩ := h
  rcases fContactAt_split keyOutput fixed highs remaining prepared hprepared known ρ s T hc with hng | hrec
  · exact Or.inl hng
  · exact Or.inr ⟨index, κ, leaf, hrev, hrec⟩

/-- A near cover whose contact carries its guess record. -/
def ForsNearRecorded (K : Ctx) (root : Digest) (outcome : Outcome) (reveals : List Coordinate) : Prop :=
  SigningTranscript.Valid outcome.2.1 ∧
  ∃ digest, cachedDigest s.cache K.p root outcome.1.message outcome.1.signature.randomness = some digest ∧
    Landed (digestIndex digest) ∧
    (∀ entry ∈ outcome.2.1, ∀ signature, entry.2 = some signature →
      ¬(entry.1 = outcome.1.message ∧ signature.randomness = outcome.1.signature.randomness)) ∧
    ∃ κ, RecordedContactAt s T K (digestIndex digest) κ (digestLeaves digest κ) ∧
      sib (digestLeaves digest κ) ∈ revealedSet reveals (digestIndex digest) κ ∧
      ∀ κ' ≠ κ, TreeCov (revealedSet reveals) (fullDigestView digest) κ'

include hprepared in
theorem forsNear_split (root : Digest) (outcome : Outcome) (reveals : List Coordinate)
    (h : ForsNear (truncateHash keyOutput) T s.cache root outcome reveals) :
    (∃ f, (ctxA keyOutput fixed highs remaining prepared known ρ).FCT T s f ∧ ¬Ctx.Recd s f) ∨
      ForsNearRecorded s T (ctxA keyOutput fixed highs remaining prepared known ρ) root outcome reveals := by
  obtain ⟨hvalid, digest, hdigest, hland, hunsigned, κ, hc, hsib, hcov⟩ := h
  rcases fContactAt_split keyOutput fixed highs remaining prepared hprepared known ρ s T hc with hng | hrec
  · exact Or.inl hng
  · exact Or.inr ⟨hvalid, digest, hdigest, hland, hunsigned, κ, hrec, hsib, hcov⟩

include hprepared hinv hT in
/-- Every component of the refined bad event `badA` of a final state is a payoff event, a recorded FORS contact
at a revealed secret, two related recorded FORS contacts, a near cover with a recorded contact, or a cover. -/
theorem badA_split (hfix : tableExtending (knownOf fixed) T = T)
    (res : Option Outcome) (reveals : List Coordinate) (entries : List (Entry HashInput))
    (h : badA keyOutput fixed highs remaining prepared.1 T (((res, reveals), entries), s.cache)) :
    payoffA keyOutput fixed highs remaining prepared known ρ T s = 1 ∨
      (∃ index κ leaf, Coordinate.fors index κ leaf 0 ∈ reveals ∧
        RecordedContactAt s T (ctxA keyOutput fixed highs remaining prepared known ρ) index κ leaf) ∨
      RecordedPair s T (ctxA keyOutput fixed highs remaining prepared known ρ) ∨
      ∃ outcome, res = some outcome ∧
        (ForsNearRecorded s T (ctxA keyOutput fixed highs remaining prepared known ρ)
            (sampleData keyOutput fixed highs remaining).root outcome reveals ∨
          ForsCover (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining).root
            outcome reveals s.cache) := by
  set K := ctxA keyOutput fixed highs remaining prepared known ρ with hK
  have hpay : ∀ P : Prop, (P → Hit K.tg prepared.2 T s ∨ K.WotsBad s ∨ (∃ f, K.FCT T s f ∧ ¬Ctx.Recd s f)) → P →
      payoffA keyOutput fixed highs remaining prepared known ρ T s = 1 := by
    intro P hP hp
    unfold payoffA Ctx.payoff
    exact ite_eq_left (hP hp)
  rcases h with hhit | hw | hrev | htwo | ⟨outcome, hres, hnear | hcov⟩
  · exact Or.inl (hpay _ (fun h => Or.inl (hit_of_bad keyOutput fixed highs remaining prepared hprepared
      known ρ s hinv T hT hfix h)) hhit)
  · exact Or.inl (hpay _ (fun h => Or.inr (Or.inl (wotsBad_of_event keyOutput fixed highs remaining
      prepared hprepared known ρ s hinv T hT h))) hw)
  · rcases revealedContact_split keyOutput fixed highs remaining prepared hprepared known ρ s T
      reveals hrev with hng | hrec
    · exact Or.inl (hpay _ (fun h => Or.inr (Or.inr h)) hng)
    · exact Or.inr (Or.inl hrec)
  · obtain ⟨f, g, hrel, hf, hg⟩ := twoFors_of_contacts keyOutput fixed highs remaining prepared hprepared
      known ρ s T htwo
    by_cases hrf : Ctx.Recd s f
    · by_cases hrg : Ctx.Recd s g
      · exact Or.inr (Or.inr (Or.inl ⟨f, g, hrel, hf, hrf, hg, hrg⟩))
      · exact Or.inl (hpay _ (fun h => Or.inr (Or.inr h)) ⟨g, hg, hrg⟩)
    · exact Or.inl (hpay _ (fun h => Or.inr (Or.inr h)) ⟨f, hf, hrf⟩)
  · rcases forsNear_split keyOutput fixed highs remaining prepared hprepared known ρ s T _ outcome
      reveals hnear with hng | hrec
    · exact Or.inl (hpay _ (fun h => Or.inr (Or.inr h)) hng)
    · exact Or.inr (Or.inr (Or.inr ⟨outcome, hres, Or.inl hrec⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨outcome, hres, Or.inr hcov⟩))

end Events

theorem inv_interp (K : Ctx) (M : HiddenRows.Model HashInput HashOutput Address Coordinate)
    (hMp : M.parse = HiddenGraph.parse K.p (candidateActive)) (hMi : M.incoming = Address.inputCoordinate)
    (tg' : Targeting HashInput HashOutput Coordinate) (initial' : QueryCache HashSpec) {α : Type}
    (comp : OracleComp (SourceCostSpec HashInput HashOutput Coordinate) α) :
    ∀ budget (s : St), K.Inv s → ∀ out ∈ support (interp tg' initial' M comp budget s), K.Inv out.2 := by
  induction comp using OracleComp.inductionOn with
  | pure value =>
      intro budget s hs out hout
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
      rw [hout]
      exact hs
  | query_bind input next ih =>
      intro budget s hs out hout
      rw [interp_query_bind] at hout
      split_ifs at hout with hcost
      · rw [support_bind] at hout
        simp only [Set.mem_iUnion, support_map, Set.mem_image] at hout
        obtain ⟨result, hresult, inner, hinner, rfl⟩ := hout
        exact ih result.1 _ result.2 (K.inv_step M hMp hMi input s hs result hresult) inner hinner
      · rw [support_pure, Set.mem_singleton_iff] at hout
        rw [hout]
        exact hs

section Final

variable (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
  (known : Knowledge Coordinate) (ρ : ℝ)
  (hknown : known ∈ support (exposeR (aboveList prepared.1)
    (knownOf fixed)))
  (tg : Targeting HashInput HashOutput Coordinate) {α : Type}
  (comp : OracleComp (SourceCostSpec HashInput HashOutput Coordinate) α) (total : ℕ)

include hknown in
theorem inv_final (out : Run HashInput Coordinate α × St)
    (hout : out ∈ support (interp tg prepared.2 (sampleModel keyOutput highs remaining) comp total
      (DebtState.start prepared.2 known))) :
    (ctxA keyOutput fixed highs remaining prepared known ρ).Inv out.2 :=
  inv_interp (ctxA keyOutput fixed highs remaining prepared known ρ) (sampleModel keyOutput highs remaining)
    (sampleModel_parse keyOutput highs)
    (sampleModel_incoming keyOutput highs) tg prepared.2 comp total _
    (inv_start keyOutput fixed highs remaining prepared known ρ hknown) out hout

include hknown in
theorem knownOf_extending_final (out : Run HashInput Coordinate α × St)
    (hout : out ∈ support (interp tg prepared.2 (sampleModel keyOutput highs remaining) comp total
      (DebtState.start prepared.2 known)))
    (T : Coordinate → Digest) (hT : tableExtending out.2.known T = T) :
    tableExtending (knownOf fixed) T = T := by
  have hext := interp_extends tg prepared.2 (sampleModel keyOutput highs remaining) comp total _ out hout
  have hbase := (exposeR_known_all _ _ _ hknown).1
  rw [← hT]
  exact tableExtending_of_extends _ _ (fun c v h => hext.2.1 c v (hbase c v h)) T

end Final

end leanSphincs.Security.PotentialA
