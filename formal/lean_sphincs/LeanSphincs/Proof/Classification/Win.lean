module

public import LeanSphincs.Proof.Classification.Accepted
public import LeanSphincs.Proof.LazyRun.FixedRun
public import LeanSphincs.Proof.LazyRun.PreparedEncodings

@[expose] public section

/-! Deterministic core: a winning non-stopped run of the rich program yields a cached hit of
a fixed target or a covered FORS digest. -/

open OracleComp OracleSpec

namespace leanSphincs.Security.HiddenBridge

variable [Params] [ShakeTable]

open Concrete Completeness _root_.leanSphincs.Security.Graph GraphCorrectness TargetAssignment HiddenGraph Assembly SeedModel Reduce Eager

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable


theorem otsSignFrom_firstEncoding (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (seed : MasterSeed) (message : HashInput) :
    ∀ (attempts start : Nat) {counter : Counter} {values : ChainIndex → Digest},
      evalWithAnswerFn f (Seeded.otsSignFrom parameter lay tree leaf seed message attempts start
          : OracleComp HashSpec (Option (Counter × (ChainIndex → Digest)))) = some (counter, values) →
      ∃ word, Prefix.firstEncoding f parameter lay tree leaf message attempts start = some (counter, word) := by
  intro attempts
  induction attempts with
  | zero => intro start counter values h; simp [Seeded.otsSignFrom] at h
  | succ attempts ih =>
      intro start counter values h
      rw [Seeded.otsSignFrom, evalWithAnswerFn_bind] at h
      cases hencode : evalWithAnswerFn f (encode parameter lay tree leaf message
          (BitVec.ofNat counterBits start) : OracleComp HashSpec (Option Encoding)) with
      | none =>
          rw [hencode] at h
          obtain ⟨word, hword⟩ := ih (start + 1) h
          exact ⟨word, by simp only [Prefix.firstEncoding, hencode, hword]⟩
      | some encoding =>
          rw [hencode] at h
          simp only [eval_sequenceFin, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact ⟨encoding, by simp only [Prefix.firstEncoding, hencode]⟩

theorem honest_counter (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey) (message : Message)
    (randomness : Randomness) (signature : Signature)
    (hland : Landed (digestIndex (Completeness.digestValue f sk message randomness)))
    (hsign : evalWithAnswerFn f (Seeded.finishSign sk message randomness) = some signature)
    (lay : Layer) :
    SignatureWitness.chosenCounter f sk.parameter sk.seed
      (SignatureWitness.index f ⟨sk.root, sk.parameter⟩ message signature) lay =
        some (signature.layers lay).counter := by
  obtain ⟨-, -, hlayers⟩ := Completeness.finishSign_spec f sk message randomness hland hsign
  obtain ⟨hots, -⟩ := Completeness.signLayer_ots f sk _ lay (hlayers lay)
  obtain ⟨word, hword⟩ := otsSignFrom_firstEncoding f sk.parameter lay _ _ sk.seed _
    encodingAttemptLimit 0 hots
  have hindex : SignatureWitness.index f ⟨sk.root, sk.parameter⟩ message signature =
      digestIndex (Completeness.digestValue f sk message signature.randomness) := rfl
  rw [hindex]
  simp only [SignatureWitness.chosenCounter, ReferenceChoice.selection]
  rw [SignatureWitness.canonicalMessage_eq, hword]
  rfl

/-! ### The fixed comparison-world events -/

section Events

variable (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs)

/-- Material of the sample whose hidden coordinates are the table's. -/
noncomputable def materialT (table : HiddenGraph.Table) : SeedModel.Material :=
  splitMaterial keyOutput highs remaining (mix fixed table)

noncomputable def answersT (table : HiddenGraph.Table) : CanonicalGraphLabels :=
  splitAnswers highs remaining (mix fixed table)

/-- Encoding targets fixed by the preparation's search results. -/
noncomputable def encTable (parameter : PublicParameter) (message : OtsKey → HashInput)
    (results : OtsKey → Option (Counter × Encoding)) : TargetAssignment.Table := fun fields =>
  (encodingAt fields).map fun key =>
    ⟨(results key).map (fun pair => Wots.encodingInput parameter key.1 key.2.1 key.2.2 (message key) pair.1),
      Completeness.pack (((results key).map Prod.snd).getD ReferenceChoice.dummyWord)⟩

/-- All fixed targets of one sample, hidden table and preparation. -/
noncomputable def compTable (table : HiddenGraph.Table) (results : OtsKey → Option (Counter × Encoding)) :
    TargetAssignment.Table := fun fields =>
  match positionAt fields with
  | some _ => referenceTable (truncateHash keyOutput)
      (materialOts (materialT keyOutput fixed highs remaining table))
      (materialFts (materialT keyOutput fixed highs remaining table))
      (PrunedGraph.active)
      (PrunedGraph.boundary
        (materialSurrogates (materialT keyOutput fixed highs remaining table)))
      (labelsOf (materialT keyOutput fixed highs remaining table)
        (answersT fixed highs remaining table)) fields
  | none => encTable (truncateHash keyOutput)
      (keyMessages (sampleData keyOutput fixed highs remaining)) results fields

end Events

/-- The verifier's message digest of a forgery, read from a cache. -/
def cachedDigest (cache : QueryCache HashSpec) (parameter : PublicParameter) (root : Digest)
    (message : Message) (randomness : Randomness) : Option MessageDigest :=
  (Completeness.allSome (α := fun _ => HashOutput) fun _ : DigestCall =>
    cache (messageDigestInput parameter root message randomness)).map
    truncateMessageDigest

/-- FORS leaves whose secret the run revealed. -/
noncomputable def revealedSet (reveals : List HiddenGraph.Coordinate) : Disclosures := fun index κ =>
  Finset.univ.filter fun leaf => HiddenGraph.Coordinate.fors index κ leaf 0 ∈ reveals

/-- A cached, landed digest of an unsigned message-randomizer pair whose FORS secrets were all revealed. -/
def ForsCover (parameter : PublicParameter) (root : Digest) (outcome : Outcome)
    (reveals : List HiddenGraph.Coordinate) (cache : QueryCache HashSpec) : Prop :=
  SigningTranscript.Valid outcome.2.1 ∧
  ∃ digest, cachedDigest cache parameter root outcome.1.message outcome.1.signature.randomness = some digest ∧
    Landed (digestIndex digest) ∧
    (∀ entry ∈ outcome.2.1, ∀ signature, entry.2 = some signature →
      ¬(entry.1 = outcome.1.message ∧ signature.randomness = outcome.1.signature.randomness)) ∧
    Covered (revealedSet reveals) (fullDigestView digest)

/-! ### Auxiliary facts for one sample -/

section Aux

variable (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs)

omit [ShakeTable] in
theorem mix_agree_fixed (table : HiddenGraph.Table) :
    ∀ coordinate, KnownCoordinate coordinate →
      mix fixed table coordinate = fixed coordinate :=
  fun coordinate h => mix_known fixed table coordinate h

omit [ShakeTable] in
theorem graphCoordinates_T (table : HiddenGraph.Table)
    (htable : tableExtending (knownOf fixed) table = table) :
    graphCoordinates (materialT keyOutput fixed highs remaining table)
      (answersT fixed highs remaining table) = table := by
  unfold materialT answersT
  rw [graphCoordinates_split, masked_mix, htable]

omit [ShakeTable] in
theorem publicData_T (table : HiddenGraph.Table) :
    GraphView.publicData (labelsOf (materialT keyOutput fixed highs remaining table)
      (answersT fixed highs remaining table)) =
      sampleData keyOutput fixed highs remaining :=
  publicData_agree keyOutput highs remaining _ fixed (mix_agree_fixed fixed table)

omit [ShakeTable] in
theorem sampleFn_answer (table : HiddenGraph.Table)
    (htable : tableExtending (knownOf fixed) table = table)
    (outside : Eager.Table) (input : HashInput) :
    sampleFn (materialT keyOutput fixed highs remaining table)
        (answersT fixed highs remaining table) outside input =
      HiddenRows.answer (sampleModel keyOutput highs remaining) table
        (outsideFn (splitMaterial keyOutput highs remaining fixed)
          (splitAnswers highs remaining fixed) outside) input := by
  rw [Reduce.sampleFn_agree, graphFn_eq_answer,
    graphCoordinates_T keyOutput fixed highs remaining table htable]
  unfold sampleModel
  rw [rowModel_answer]
  have hparameter : parameter (materialT keyOutput fixed highs remaining table) =
      truncateHash keyOutput := rfl
  rw [hparameter]
  unfold materialT answersT
  rw [answer_congr_high _ _ _ _ (fun address => highs address.outputCoordinate) _ _
    (fun address hactive => highHalves_split keyOutput highs remaining _ address hactive)]
  simp only [labelsOf_pair]
  unfold outsideFn
  rw [structCache_agree keyOutput highs remaining _ fixed (mix_agree_fixed fixed table)]

end Aux

omit [ShakeTable] in
theorem answer_extend_final {A : Type} (model : HiddenRows.Model HashInput HashOutput A HiddenGraph.Coordinate)
    (table : HiddenGraph.Table) (base cacheF : QueryCache HashSpec)
    (hbase : ∀ input answer, base input = some answer → cacheF input = some answer)
    (input : HashInput) (hshort : Short.IsShort input) :
    HiddenRows.answer model table (extend base (fun short => finalFn model table cacheF short.val)) input =
      finalFn model table cacheF input := by
  have houtside : extend base (fun short => finalFn model table cacheF short.val) input =
      (cacheF input).getD 0 ∨ (∃ query, model.parse input = some query ∧
        query.2 = table (model.incoming query.1)) ∨
      (model.parse input = none ∧ HiddenRows.pairAnswer model table input ≠ none) := by
    unfold extend
    cases hb : base input with
    | some answer => left; rw [hbase _ _ hb]; rfl
    | none =>
        simp only [Option.getD_none, hshort, ↓reduceDIte]
        unfold finalFn HiddenRows.answer
        cases hp : model.parse input with
        | none =>
            cases hpa : HiddenRows.pairAnswer model table input with
            | none => left; rfl
            | some pairValue => right; right; exact ⟨rfl, Option.some_ne_none _⟩
        | some query =>
            by_cases hmatch : query.2 = table (model.incoming query.1)
            · right; left; exact ⟨query, rfl, hmatch⟩
            · left; simp [hmatch]
  unfold finalFn HiddenRows.answer
  cases hp : model.parse input with
  | none =>
      simp only [Option.elim_none]
      cases hpa : HiddenRows.pairAnswer model table input with
      | some pairValue => rfl
      | none =>
          simp only [Option.getD_none]
          rcases houtside with h | ⟨query, hq, _⟩ | ⟨_, hne⟩
          · exact h
          · rw [hp] at hq; cases hq
          · exact absurd hpa hne
  | some query =>
      simp only [Option.elim_some]
      split_ifs with hmatch
      · rfl
      · rcases houtside with h | ⟨query', hq, hmatch'⟩ | ⟨hq, _⟩
        · exact h
        · rw [hp] at hq
          cases hq
          exact absurd hmatch' hmatch
        · rw [hp] at hq
          cases hq

omit [ShakeTable] in
theorem preparation_support (parameter : PublicParameter) (message : OtsKey → HashInput)
    (base : QueryCache HashSpec) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support ((simulateQ randomOracle (searchAll parameter message)).run base))
    (f : QueryImpl HashSpec Id) (hf : prepared.2.AgreesWithFn f) :
    base ≤ prepared.2 ∧ ∀ key : OtsKey, Prefix.firstEncoding f parameter key.1 key.2.1 key.2.2 (message key)
      encodingAttemptLimit 0 = prepared.1 key := by
  obtain ⟨hle, heval⟩ := replay_hash_support _ base prepared.1 prepared.2 hprepared f hf
  refine ⟨hle, fun key => ?_⟩
  rw [← heval, searchAll]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_sequenceFin]
  rw [← ReferenceChoice.eval_search]

/-! ### Runs: short entries, cost, seed choice and support transfer -/

omit [ShakeTable] in
theorem OnlyC.withReveals {α : Type} {computation : OracleComp GraphView.CostSpec α}
    (h : OnlyC computation) : OnlyC (withReveals computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact OnlyC.pure' _
  | query_bind input next ih =>
      obtain ⟨hinput, hnext⟩ := onlyC_query_bind h
      rw [withReveals_query_bind']
      exact OnlyC.bind (OnlyC.query hinput) (fun value => OnlyC.map _ (ih value (hnext value)))

omit [ShakeTable] in
theorem costRun_entries_short {α : Type} (f : HashInput → HashOutput) (table : HiddenGraph.Table)
    (computation : OracleComp GraphView.CostSpec α) (h : OnlyC computation)
    (result : α × List (HiddenCost.Entry HashInput)) (hresult : result ∈ support (Stop.costRun f table computation)) :
    ∀ input, Sum.inl input ∈ result.2 → Short.IsShort input := by
  induction computation using OracleComp.inductionOn generalizing result with
  | pure value =>
      rw [Stop.costRun_pure, support_pure, Set.mem_singleton_iff] at hresult
      subst result
      intro input hinput
      simp at hinput
  | query_bind input next ih =>
      obtain ⟨hinput, hnext⟩ := onlyC_query_bind h
      rw [Stop.costRun_query_bind, mem_support_bind_iff] at hresult
      obtain ⟨answer, _, hresult⟩ := hresult
      rw [support_map] at hresult
      obtain ⟨tail, htail, rfl⟩ := hresult
      intro bytes hbytes
      rcases List.mem_append.mp hbytes with hrec | hrest
      · rcases input with (draw | (other | coordinate)) | (amount | honest) <;> simp [HiddenCost.recorded] at hrec
        subst hrec
        by_contra hlong
        exact hinput hlong
      · exact ih answer (hnext answer) tail htail bytes hrest

omit [ShakeTable] in
theorem costRun_withReveals_cap_cost {α : Type} (f : HashInput → HashOutput) (table : HiddenGraph.Table)
    (computation : OracleComp GraphView.CostSpec α) (budget : Nat)
    (result : (Option α × List HiddenGraph.Coordinate) × List (HiddenCost.Entry HashInput))
    (hresult : result ∈ support (Stop.costRun f table (withReveals (HiddenCost.cap computation budget)))) :
    HiddenCost.traceCost result.2 ≤ budget := by
  induction computation using OracleComp.inductionOn generalizing budget result with
  | pure value =>
      change result ∈ support (Stop.costRun f table (withReveals
        (pure (some value) : OracleComp GraphView.CostSpec _))) at hresult
      rw [costRun_withReveals_pure, support_pure, Set.mem_singleton_iff] at hresult
      subst result
      simp [HiddenCost.traceCost]
  | query_bind input next ih =>
      rw [cap_query_bind_gen] at hresult
      split at hresult
      · rename_i hcost
        rw [costRun_withReveals_query_bind, mem_support_bind_iff] at hresult
        obtain ⟨answer, _, hresult⟩ := hresult
        rw [support_map] at hresult
        obtain ⟨tail, htail, rfl⟩ := hresult
        have h := ih answer _ tail htail
        rw [HiddenCost.traceCost_append, HiddenCost.recorded_cost]
        omega
      · rw [costRun_withReveals_pure, support_pure, Set.mem_singleton_iff] at hresult
        subst result
        simp [HiddenCost.traceCost]

omit [ShakeTable] in
theorem ordinary_length_le_cost (entries : List (HiddenCost.Entry HashInput)) :
    (entries.filterMap fun entry => match entry with
      | .inl input => some input
      | .inr _ => none).length ≤ HiddenCost.traceCost entries := by
  induction entries with
  | nil => simp
  | cons entry entries ih =>
      cases entry with
      | inl input =>
          simp only [List.filterMap_cons, List.length_cons, HiddenCost.traceCost, List.map_cons,
            List.sum_cons, HiddenCost.entryCost] at ih ⊢
          omega
      | inr amount =>
          simp only [List.filterMap_cons, HiddenCost.traceCost, List.map_cons, List.sum_cons] at ih ⊢
          omega

omit [ShakeTable] in
theorem exists_seed_avoiding (inputs : List HashInput) (hlength : inputs.length < 2 ^ 256) :
    ∃ seed : MasterSeed, ∀ input ∈ inputs, ¬SeedGuess.SeedHit input seed := by
  let named : Finset MasterSeed := (inputs.filterMap SeedGuess.parseSeed).toFinset
  have hcard : named.card < (Finset.univ : Finset MasterSeed).card := by
    rw [Finset.card_univ]
    calc named.card ≤ (inputs.filterMap SeedGuess.parseSeed).length := List.toFinset_card_le _
      _ ≤ inputs.length := List.length_filterMap_le _ _
      _ < 2 ^ 256 := hlength
      _ = Fintype.card MasterSeed := by simp
  obtain ⟨seed, -, hseed⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨seed, fun input hinput hhit => hseed ?_⟩
  have hparse := (SeedGuess.parseSeed_eq_some_iff input seed).mpr hhit
  simp only [named, List.mem_toFinset, List.mem_filterMap]
  exact ⟨input, hinput, hparse⟩

omit [ShakeTable] in
theorem costRun_support_congr {α : Type} (f g : HashInput → HashOutput) (table : HiddenGraph.Table)
    (computation : OracleComp GraphView.CostSpec α) (result : α × List (HiddenCost.Entry HashInput))
    (hresult : result ∈ support (Stop.costRun f table computation))
    (hagree : ∀ input, Sum.inl input ∈ result.2 → f input = g input) :
    result ∈ support (Stop.costRun g table computation) := by
  induction computation using OracleComp.inductionOn generalizing result with
  | pure value => simpa [Stop.costRun_pure] using hresult
  | query_bind input next ih =>
      rw [Stop.costRun_query_bind, mem_support_bind_iff] at hresult ⊢
      obtain ⟨answer, hanswer, hresult⟩ := hresult
      rw [support_map] at hresult
      obtain ⟨tail, htail, rfl⟩ := hresult
      have htailAgree : ∀ x, Sum.inl x ∈ tail.2 → f x = g x :=
        fun x hx => hagree x (List.mem_append_right _ hx)
      refine ⟨answer, ?_, by rw [support_map]; exact ⟨tail, ih answer tail htail htailAgree, rfl⟩⟩
      rcases input with (draw | (bytes | coordinate)) | amount
      · exact hanswer
      · have hb := hagree bytes (by simp [HiddenCost.recorded])
        simpa [Stop.fixedCostP, hb] using hanswer
      · exact hanswer
      · exact hanswer

/-! ### Reachable coordinates of the sample model -/

omit [ShakeTable] in
theorem knownOf_known (fixed : HiddenGraph.Table) (coordinate : Coordinate)
    (value : Digest) (h : knownOf fixed coordinate = some value) :
    KnownCoordinate coordinate :=
  (knownOf_ne_none_iff fixed coordinate).mp (h ▸ Option.some_ne_none value)

/-- A knowledge that holds only fixed coordinates and values of FORS leaves. -/
def FixedOrValue (known : HiddenReveal.Knowledge Coordinate) : Prop :=
  ∀ c v, known c = some v → KnownCoordinate c ∨ ∃ index κ leaf, c = .fors index κ leaf 1

omit [ShakeTable] in
/-- A reachable FORS secret was revealed. -/
theorem reach_fors (keyOutput : HashOutput) (highs : CoordinateHighs) {remaining : RemainingOutputs}
    (known : HiddenReveal.Knowledge Coordinate)
    (hknown : FixedOrValue known)
    (reveals : List Coordinate) (coordinate : Coordinate)
    (h : Reach (sampleModel keyOutput highs remaining) known reveals coordinate) :
    ∀ index κ leaf, coordinate = .fors index κ leaf 0 → Coordinate.fors index κ leaf 0 ∈ reveals := by
  induction h with
  | known coordinate value hvalue =>
      intro index κ leaf heq
      subst heq
      rcases hknown _ value hvalue with hfixed | ⟨index', κ', leaf', hvalueC⟩
      · simp [KnownCoordinate] at hfixed
      · simp at hvalueC
  | reveal coordinate hmem =>
      intro index κ leaf heq
      subst heq
      exact hmem
  | succ address _ _ =>
      intro index κ leaf heq
      cases address <;> simp [sampleModel, rowModel, Address.outputCoordinate] at heq

omit [ShakeTable] in
/-- A reachable chain value of a retained key is at or above the word bounding the reveals. -/
theorem reach_chain (keyOutput : HashOutput) (highs : CoordinateHighs) {remaining : RemainingOutputs}
    (known : HiddenReveal.Knowledge Coordinate)
    (hknown : FixedOrValue known)
    (reveals : List Coordinate) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hactive : PrunedGraph.KeyActive lay tree leaf) (word : Encoding)
    (hreveals : ∀ (chain : ChainIndex) (position : Digit),
      Coordinate.chain lay tree leaf chain position ∈ reveals → (word chain).val ≤ position.val)
    (coordinate : Coordinate)
    (h : Reach (sampleModel keyOutput highs remaining) known reveals coordinate) :
    ∀ (chain : ChainIndex) (position : Digit),
      coordinate = .chain lay tree leaf chain position → (word chain).val ≤ position.val := by
  induction h with
  | known coordinate value hvalue =>
      intro chain position heq
      subst heq
      rcases hknown _ value hvalue with (htop | hout) | ⟨index', κ', leaf', hvalueC⟩
      · have := (word chain).isLt
        omega
      · exact (hout hactive).elim
      · cases hvalueC
  | reveal coordinate hmem =>
      intro chain position heq
      subst heq
      exact hreveals chain position hmem
  | succ address _ ih =>
      intro chain position heq
      cases address with
      | chain lay' tree' leaf' chainIdx step =>
          simp only [sampleModel, rowModel, Address.outputCoordinate, Coordinate.chain.injEq] at heq
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
          have hprev := ih chainIdx ⟨step.val, by have := step.isLt; omega⟩ rfl
          simp only at hprev ⊢
          omega
      | fleaf index κ leaf =>
          simp [sampleModel, rowModel, Address.outputCoordinate] at heq

/-! ### Small helpers -/

omit [ShakeTable] in
theorem firstEncoding_congr (f g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput)
    (h : ∀ counter : Counter, f (Wots.encodingInput parameter lay tree leaf message counter) =
      g (Wots.encodingInput parameter lay tree leaf message counter)) :
    ∀ attempts start, Prefix.firstEncoding f parameter lay tree leaf message attempts start =
      Prefix.firstEncoding g parameter lay tree leaf message attempts start := by
  have hencode : ∀ counter : Counter,
      evalWithAnswerFn f (encode parameter lay tree leaf message counter : OracleComp HashSpec (Option Encoding)) =
        evalWithAnswerFn g (encode parameter lay tree leaf message counter : OracleComp HashSpec (Option Encoding)) := by
    intro counter
    simp only [encode, evalWithAnswerFn_bind, eval_oracleHash, evalWithAnswerFn_pure]
    rw [show f (tweakableHashInput parameter (.encoding lay tree leaf) (message ++ bytesBE 4 counter)) =
      g (tweakableHashInput parameter (.encoding lay tree leaf) (message ++ bytesBE 4 counter)) from
      h counter]
  intro attempts
  induction attempts with
  | zero => intro start; rfl
  | succ attempts ih =>
      intro start
      simp only [Prefix.firstEncoding, hencode, ih]

omit [ShakeTable] in
theorem digestInputs_mem (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (call : DigestCall) :
    messageDigestInput pk.parameter pk.root message signature.randomness ∈
      SignatureWitness.trace f pk message signature := by
  unfold SignatureWitness.trace
  rw [Concrete.verify]
  apply queriedInputs_mono_bind_left
  unfold messageDigest
  apply queriedInputs_mono_bind_left
  apply queriedInputs_sequenceFin_component f _ call
  unfold messageDigestCall
  simp only [oracleHash, HasQuery.query]
  rw [← bind_pure (liftM _), queriedInputs_query_bind]
  exact List.mem_cons_self

omit [ShakeTable] in
theorem OnlyC.costGameX (parameter : PublicParameter) (data : GraphView.PublicData) (adversary : Adversary) :
    OnlyC (HiddenBridge.costGameX parameter data (Internalize.internalize adversary)) := by
  unfold HiddenBridge.costGameX HiddenBridge.costRestX
  refine OnlyC.bind (OnlyC.tick _) (fun _ => ?_)
  refine OnlyC.bind ?_ (fun output => ?_)
  · exact OnlyC.costInteraction _ _ _ (Internalize.OnlyAdv.map _ (Internalize.OnlyAdv.internal _ _))
  · exact OnlyC.bind (OnlyC.liftHash (Short.Only.verify _ _ _)) (fun _ => OnlyC.pure' _)

omit [ShakeTable] in
theorem sampleModel_parse (keyOutput : HashOutput) (highs : CoordinateHighs) {remaining : RemainingOutputs} :
    (sampleModel keyOutput highs remaining).parse =
      HiddenGraph.parse (truncateHash keyOutput) (candidateActive) := by
  simp only [sampleModel, rowModel]

omit [ShakeTable] in
theorem sampleModel_incoming (keyOutput : HashOutput) (highs : CoordinateHighs) {remaining : RemainingOutputs} :
    (sampleModel keyOutput highs remaining).incoming = Address.inputCoordinate := by
  simp only [sampleModel, rowModel]

omit [ShakeTable] in
theorem sampleModel_outgoing (keyOutput : HashOutput) (highs : CoordinateHighs) {remaining : RemainingOutputs} :
    (sampleModel keyOutput highs remaining).outgoing = Address.outputCoordinate := by
  simp only [sampleModel, rowModel]

section Sample

variable (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs) (table : HiddenGraph.Table)
  (htable : tableExtending (knownOf fixed) table = table)

include htable in
omit [ShakeTable] in
theorem canonicalRow_input (address : Address) :
    HiddenGraph.input (truncateHash keyOutput) (address, table address.inputCoordinate) =
      canonicalGraphInput (truncateHash keyOutput)
        (materialOts (materialT keyOutput fixed highs remaining table))
        (materialFts (materialT keyOutput fixed highs remaining table)) address.position
        (labelsOf (materialT keyOutput fixed highs remaining table)
          (answersT fixed highs remaining table)) := by
  have h := HiddenGraph.coordinates_input (truncateHash keyOutput)
    (materialOts (materialT keyOutput fixed highs remaining table))
    (materialFts (materialT keyOutput fixed highs remaining table))
    (labelsOf (materialT keyOutput fixed highs remaining table)
      (answersT fixed highs remaining table)) address
  have hcoord := graphCoordinates_T keyOutput fixed highs remaining table htable
  unfold graphCoordinates at hcoord
  rw [hcoord] at h
  exact h

omit [ShakeTable] in
/-- The canonical input of an active position has no target. -/
theorem targets_canonical (results : OtsKey → Option (Counter × Encoding)) (position : Position)
    (hactive : PrunedGraph.active position) :
    targets (truncateHash keyOutput) (compTable keyOutput fixed highs remaining table results)
      (canonicalGraphInput (truncateHash keyOutput)
        (materialOts (materialT keyOutput fixed highs remaining table))
        (materialFts (materialT keyOutput fixed highs remaining table)) position
        (labelsOf (materialT keyOutput fixed highs remaining table)
          (answersT fixed highs remaining table))) = ∅ := by
  refine canonical_input_excluded _ _ _ (hashDomainFields position.domain)
    ⟨some _, truncateHash (labelsOf (materialT keyOutput fixed highs remaining table)
      (answersT fixed highs remaining table) position)⟩
    ⟨_, Graph.canonicalPayload_ne _ _ _ _, rfl⟩ ?_ rfl
  simp only [compTable, (positionAt_some_iff _ position).2 rfl]
  exact referenceTable_active _ _ _ _ _ _ position hactive

include htable in
omit [ShakeTable] in
theorem not_canonicalRow_of_target (results : OtsKey → Option (Counter × Encoding)) (input : HashInput)
    (hhit : (targets (truncateHash keyOutput)
      (compTable keyOutput fixed highs remaining table results) input).Nonempty) :
    ∀ query, (sampleModel keyOutput highs remaining).parse input = some query →
      ¬query.2 = table ((sampleModel keyOutput highs remaining).incoming query.1) := by
  intro query hparse hmatch
  rw [sampleModel_parse] at hparse
  rw [sampleModel_incoming] at hmatch
  obtain ⟨rfl, hactive⟩ := (parse_some_iff _ _ input query).mp hparse
  obtain ⟨address, value⟩ := query
  simp only at hmatch
  subst hmatch
  rw [canonicalRow_input keyOutput fixed highs remaining table htable address,
    targets_canonical keyOutput fixed highs remaining table results _ hactive] at hhit
  exact Finset.not_nonempty_empty hhit

include htable in
omit [ShakeTable] in
/-- An input with a target is not the canonical input of a pair row. -/
theorem not_canonicalPair_of_target (results : OtsKey → Option (Counter × Encoding)) (input : HashInput)
    (hhit : (targets (truncateHash keyOutput)
      (compTable keyOutput fixed highs remaining table results) input).Nonempty) :
    HiddenRows.pairAnswer (sampleModel keyOutput highs remaining) table input = none := by
  cases hpa : HiddenRows.pairAnswer (sampleModel keyOutput highs remaining) table input with
  | none => rfl
  | some value =>
      unfold sampleModel at hpa
      obtain ⟨index, κ, nd, rfl, -⟩ := pairAnswer_some hpa
      have hcoord := graphCoordinates_T keyOutput fixed highs remaining table htable
      unfold graphCoordinates at hcoord
      have h := targets_canonical keyOutput fixed highs remaining table results (pairPosition index κ nd) trivial
      rw [HiddenGraph.canonicalGraphInput_pair, hcoord] at h
      rw [h] at hhit
      exact (Finset.not_nonempty_empty hhit).elim

end Sample

/-! ### Unparsed and noncanonical inputs read the final cache -/

omit [ShakeTable] in
theorem parse_tweakable_none (parameter parameter' : PublicParameter) (active : Address → Prop) (domain : HashDomain)
    (payload : HashInput) (hdomain : ∀ address : Address, address.position.domain ≠ domain)
    (hrange : domain.InRange) :
    HiddenGraph.parse parameter active (tweakableHashInput parameter' domain payload) = none := by
  cases hparse : HiddenGraph.parse parameter active (tweakableHashInput parameter' domain payload) with
  | none => rfl
  | some query =>
      obtain ⟨heq, -⟩ := (parse_some_iff parameter active _ query).mp hparse
      have h := tweakableInput_injective heq
      exact (hdomain query.1 (hashFields_injective hrange (Position.domain_inRange _) h.1).symm).elim

omit [ShakeTable] in
/-- An input that is no pair input is the input of no pair row. -/
theorem sampleModel_pair_none (keyOutput : HashOutput) (highs : CoordinateHighs) {remaining : RemainingOutputs}
    (input : HashInput) (hnot : ∀ index κ nd a b, input ≠ pairInput (truncateHash keyOutput) index κ nd a b) :
    (sampleModel keyOutput highs remaining).pair input = none := by
  rw [sampleModel_pair, pairRow]
  exact dite_eq_right fun ⟨_, hx⟩ => hnot _ _ _ _ _ hx.symm

omit [ShakeTable] in
/-- An encoding input is no row input and no pair input. -/
theorem plain_encoding (keyOutput : HashOutput) (highs : CoordinateHighs) {remaining : RemainingOutputs}
    (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (payload : HashInput) :
    (sampleModel keyOutput highs remaining).Plain (tweakableHashInput parameter (.encoding lay tree leaf) payload) := by
  refine ⟨?_, sampleModel_pair_none keyOutput highs _ fun index κ nd a b heq => ?_⟩
  · rw [sampleModel_parse]
    exact parse_tweakable_none _ _ _ _ _
      (fun address => by cases address <;> simp [Address.position, Position.domain]) (by trivial)
  · have htag := congrArg TweakFields.type (tweakableInput_injective heq).1
    simp [pairPosition, Position.domain, hashDomainFields, instanceFields, treeFields] at htag

omit [ShakeTable] in
theorem finalFn_unparsed (keyOutput : HashOutput) (highs : CoordinateHighs) {remaining : RemainingOutputs} (table : HiddenGraph.Table)
    (cacheF : QueryCache HashSpec) (input : HashInput)
    (hnot : ∀ query, (sampleModel keyOutput highs remaining).parse input = some query →
      ¬query.2 = table ((sampleModel keyOutput highs remaining).incoming query.1))
    (hpair : HiddenRows.pairAnswer (sampleModel keyOutput highs remaining) table input = none) :
    finalFn (sampleModel keyOutput highs remaining) table cacheF input = (cacheF input).getD 0 := by
  unfold finalFn HiddenRows.answer
  cases hparse : (sampleModel keyOutput highs remaining).parse input with
  | none => simp only [Option.elim_none, hpair, Option.getD_none]
  | some query =>
      simp only [Option.elim_some]
      rw [ite_eq_right (hnot query hparse)]

omit [ShakeTable] in
theorem encoding_not_row (keyOutput : HashOutput) (highs : CoordinateHighs) {remaining : RemainingOutputs} (table : HiddenGraph.Table)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) (counter : Counter) :
    ∀ query, (sampleModel keyOutput highs remaining).parse
      (Wots.encodingInput (truncateHash keyOutput) lay tree leaf message counter) = some query →
      ¬query.2 = table ((sampleModel keyOutput highs remaining).incoming query.1) := by
  intro query hparse
  rw [Wots.encodingInput, (plain_encoding keyOutput highs _ lay tree leaf _).1] at hparse
  cases hparse

omit [ShakeTable] in
/-- An input at a domain of no FORS node of height 1 has no canonical pair answer. -/
theorem tweakable_not_pair (keyOutput : HashOutput) (highs : CoordinateHighs) {remaining : RemainingOutputs}
    (table : HiddenGraph.Table) (domain : HashDomain) (payload : HashInput) (hrange : domain.InRange)
    (hdomain : ∀ index κ nd, (pairPosition index κ nd).domain ≠ domain) :
    HiddenRows.pairAnswer (sampleModel keyOutput highs remaining) table
      (tweakableHashInput (truncateHash keyOutput) domain payload) = none :=
  HiddenRows.pairAnswer_of_pair_none _ _ _ <| sampleModel_pair_none keyOutput highs _ fun index κ nd _ _ heq =>
    hdomain index κ nd
      (hashFields_injective hrange (Position.domain_inRange _) (tweakableInput_injective heq).1).symm

omit [ShakeTable] in
theorem encoding_not_pair (keyOutput : HashOutput) (highs : CoordinateHighs) {remaining : RemainingOutputs}
    (table : HiddenGraph.Table) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput)
    (counter : Counter) :
    HiddenRows.pairAnswer (sampleModel keyOutput highs remaining) table
      (Wots.encodingInput (truncateHash keyOutput) lay tree leaf message counter) = none :=
  HiddenRows.pairAnswer_of_pair_none _ _ _ (plain_encoding keyOutput highs _ lay tree leaf _).2

omit [ShakeTable] in
theorem message_not_row (keyOutput : HashOutput) (highs : CoordinateHighs) {remaining : RemainingOutputs} (table : HiddenGraph.Table)
    (root : Digest) (message : Message) (randomness : Randomness) :
    ∀ query, (sampleModel keyOutput highs remaining).parse
      (messageDigestInput (truncateHash keyOutput) root message randomness) = some query →
      ¬query.2 = table ((sampleModel keyOutput highs remaining).incoming query.1) := by
  intro query hparse
  rw [sampleModel_parse, parse_digest_none] at hparse
  cases hparse

omit [ShakeTable] in
theorem message_not_pair (keyOutput : HashOutput) (highs : CoordinateHighs) {remaining : RemainingOutputs}
    (parameter : PublicParameter) (root : Digest) (message : Message) (randomness : Randomness) :
    (sampleModel keyOutput highs remaining).pair (messageDigestInput parameter root message randomness) = none :=
  sampleModel_pair_none keyOutput highs _ fun index κ nd a b heq =>
    messageDigestInput_ne_tweakable _ _ _ _ _ _ _
      (by rw [List.length_append, bytesLE_length, bytesLE_length]; omega) heq

omit [ShakeTable] in
theorem tweakable_not_seedHit (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput)
    (seed : MasterSeed) : ¬SeedGuess.SeedHit (tweakableHashInput parameter domain payload) seed := by
  rintro ⟨parameter', derive, heq⟩
  exact keygenInput_ne_hashInput parameter' parameter derive domain seed payload heq

theorem fullTable_eq (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (table : HiddenGraph.Table)
    (results : OtsKey → Option (Counter × Encoding)) (f : QueryImpl HashSpec Id) (seed : MasterSeed)
    (hagreement : SeedModel.TableAgreement seed (materialT keyOutput fixed highs remaining table))
    (hselection : ∀ key : OtsKey, ReferenceChoice.selection f (truncateHash keyOutput) key.1 key.2.1
      key.2.2 (keyMessages (sampleData keyOutput fixed highs remaining) key) = results key) :
    fullTable f (truncateHash keyOutput) seed
        (labelsOf (materialT keyOutput fixed highs remaining table)
          (answersT fixed highs remaining table)) =
      compTable keyOutput fixed highs remaining table results := by
  funext fields
  unfold fullTable compTable
  cases positionAt fields with
  | some position =>
      dsimp only
      unfold graphTable
      have h1 : materialOts (materialT keyOutput fixed highs remaining table) =
          otsSecrets f (truncateHash keyOutput) seed :=
        GraphCorrectness.materialOts_eq f seed _ hagreement
      have h2 : materialFts (materialT keyOutput fixed highs remaining table) =
          ftsSecrets f (truncateHash keyOutput) seed :=
        GraphCorrectness.materialFts_eq f seed _ hagreement
      have h3 : materialSurrogates (materialT keyOutput fixed highs remaining table) =
          surrogates (truncateHash keyOutput) seed :=
        GraphCorrectness.materialSurrogates_eq seed _ hagreement
      rw [← h1, ← h2, ← h3]
  | none =>
      dsimp only
      unfold encodingEntry encTable
      refine congrArg (fun g => Option.map g (encodingAt fields)) (funext fun key => ?_)
      have hmsg : labelMessage (labelsOf (materialT keyOutput fixed highs remaining table)
          (answersT fixed highs remaining table)) key =
          keyMessages (sampleData keyOutput fixed highs remaining) key := by
        unfold labelMessage keyMessages
        rw [publicData_T]
      rw [hmsg]
      unfold ReferenceChoice.exemptInput ReferenceChoice.target ReferenceChoice.word
      rw [hselection key]

omit [ShakeTable] in
theorem selection_of_agree (parameter : PublicParameter) (message : OtsKey → HashInput)
    (results : OtsKey → Option (Counter × Encoding)) (f g : QueryImpl HashSpec Id)
    (hsearch : ∀ key : OtsKey, Prefix.firstEncoding g parameter key.1 key.2.1 key.2.2 (message key)
      encodingAttemptLimit 0 = results key)
    (hagree : ∀ (key : OtsKey) (counter : Counter),
      f (Wots.encodingInput parameter key.1 key.2.1 key.2.2 (message key) counter) =
        g (Wots.encodingInput parameter key.1 key.2.1 key.2.2 (message key) counter))
    (key : OtsKey) :
    ReferenceChoice.selection f parameter key.1 key.2.1 key.2.2 (message key) = results key := by
  unfold ReferenceChoice.selection
  rw [firstEncoding_congr f g _ _ _ _ _ (hagree key), hsearch key]

omit [ShakeTable] in
theorem cached_hit (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (table : HiddenGraph.Table)
    (htable : tableExtending (knownOf fixed) table = table)
    (results : OtsKey → Option (Counter × Encoding)) (cacheF : QueryCache HashSpec)
    (f : QueryImpl HashSpec Id) (entries : List (HiddenCost.Entry HashInput))
    (hagree : ∀ input, Sum.inl input ∈ entries →
      f input = finalFn (sampleModel keyOutput highs remaining) table cacheF input)
    (hcached : CachedQueries (sampleModel keyOutput highs remaining) table cacheF entries)
    (input : HashInput) (hentry : Sum.inl input ∈ entries)
    (hmem : truncateHash (f input) ∈ targets (truncateHash keyOutput)
      (compTable keyOutput fixed highs remaining table results) input)
    (haccepted : ¬CacheMatch.Rejected input (f input)) :
    CacheMatch.Bad (targets (truncateHash keyOutput)
      (compTable keyOutput fixed highs remaining table results)) cacheF := by
  have hnot := not_canonicalRow_of_target keyOutput fixed highs remaining table htable
    results input ⟨_, hmem⟩
  have hpair := not_canonicalPair_of_target keyOutput fixed highs remaining table htable
    results input ⟨_, hmem⟩
  obtain ⟨answer, hanswer⟩ := Option.ne_none_iff_exists'.mp (hcached input hentry hnot hpair)
  have hfin := finalFn_unparsed keyOutput highs table cacheF input hnot hpair
  rw [hanswer] at hfin
  have hvalue : f input = answer := (hagree input hentry).trans hfin
  subst hvalue
  exact ⟨input, _, hanswer, hmem, haccepted⟩

omit [ShakeTable] in
theorem queried_fleaf_revealed (keyOutput : HashOutput) (highs : CoordinateHighs) {remaining : RemainingOutputs}
    (known : HiddenReveal.Knowledge Coordinate)
    (hknown : FixedOrValue known)
    (table : HiddenGraph.Table) (reveals : List Coordinate) (entries : List (HiddenCost.Entry HashInput))
    (hguess : NoHiddenGuess (sampleModel keyOutput highs remaining) table known reveals entries)
    (index : Index) (κ : FTree) (leaf : FLeaf)
    (hmem : Sum.inl (tweakableHashInput (truncateHash keyOutput) (.forsLeaf index κ leaf)
      (bytesLE hashBytes (table (.fors index κ leaf 0)))) ∈ entries) :
    Coordinate.fors index κ leaf 0 ∈ reveals := by
  have hparse : (sampleModel keyOutput highs remaining).parse
      (tweakableHashInput (truncateHash keyOutput) (.forsLeaf index κ leaf)
        (bytesLE hashBytes (table (.fors index κ leaf 0)))) =
      some (.fleaf index κ leaf, table (.fors index κ leaf 0)) := by
    rw [sampleModel_parse]
    exact parse_input _ _ (.fleaf index κ leaf, _) trivial
  have hreach := hguess _ hmem _ hparse (by rw [sampleModel_incoming]; rfl)
  rw [sampleModel_incoming] at hreach
  exact reach_fors keyOutput highs known hknown reveals _ hreach index κ leaf rfl

omit [ShakeTable] in
theorem queried_chain_reach (keyOutput : HashOutput) (highs : CoordinateHighs) {remaining : RemainingOutputs}
    (known : HiddenReveal.Knowledge Coordinate)
    (hknown : FixedOrValue known)
    (table : HiddenGraph.Table) (reveals : List Coordinate) (entries : List (HiddenCost.Entry HashInput))
    (hguess : NoHiddenGuess (sampleModel keyOutput highs remaining) table known reveals entries)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hactive : PrunedGraph.KeyActive lay tree leaf) (word : Encoding)
    (hreveals : ∀ (chain : ChainIndex) (position : Digit),
      Coordinate.chain lay tree leaf chain position ∈ reveals → (word chain).val ≤ position.val)
    (chain : ChainIndex) (step : ChainStep)
    (hmem : Sum.inl (tweakableHashInput (truncateHash keyOutput) (.chain lay tree leaf chain step)
      (bytesLE hashBytes (table (.chain lay tree leaf chain ⟨step.val, by have := step.isLt; omega⟩)))) ∈
        entries) :
    (word chain).val ≤ step.val := by
  have hparse : (sampleModel keyOutput highs remaining).parse
      (tweakableHashInput (truncateHash keyOutput) (.chain lay tree leaf chain step)
        (bytesLE hashBytes (table (.chain lay tree leaf chain ⟨step.val, by have := step.isLt; omega⟩)))) =
      some (.chain lay tree leaf chain step,
        table (.chain lay tree leaf chain ⟨step.val, by have := step.isLt; omega⟩)) := by
    rw [sampleModel_parse]
    exact parse_input _ _ (.chain lay tree leaf chain step, _) hactive
  have hreach := hguess _ hmem _ hparse (by rw [sampleModel_incoming]; rfl)
  rw [sampleModel_incoming] at hreach
  exact reach_chain keyOutput highs known hknown reveals lay tree leaf hactive word hreveals _ hreach chain _ rfl

omit [ShakeTable] in
theorem allSome_some {n : Nat} {α : Fin n → Type} {values : (i : Fin n) → Option (α i)}
    {found : (i : Fin n) → α i} (h : allSome values = some found) (i : Fin n) :
    values i = some (found i) := by
  unfold allSome at h
  split at h
  · rename_i hall
    cases h
    exact (Option.some_get (hall i)).symm
  · cases h

theorem revealed_chain_word (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (seed : MasterSeed)
    (data : GraphView.PublicData) (log : QueryLog SigningSpec) (reveals : List Coordinate)
    (hgood : LogGood f parameter seed data log reveals)
    (hdata : GraphView.DataCorrect f parameter seed data)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hactive : PrunedGraph.KeyActive lay tree leaf) (chain : ChainIndex) (position : Digit)
    (hmem : Coordinate.chain lay tree leaf chain position ∈ reveals) :
    (ReferenceChoice.word f parameter lay tree leaf
      (SignatureWitness.keyMessageValue f parameter seed (lay, tree, leaf)) chain).val ≤ position.val := by
  obtain ⟨entry, -, signature, -, hcoordinate⟩ := hgood.2 _ hmem
  unfold revealsOf at hcoordinate
  dsimp only at hcoordinate
  generalize digestIndex (evalWithAnswerFn f (messageDigest parameter data.root entry.1
    signature.randomness : OracleComp HashSpec MessageDigest)) = index at hcoordinate
  cases hfound : GraphView.assembledEncodings f parameter data index with
  | none => rw [hfound] at hcoordinate; cases hcoordinate
  | some found =>
      rw [hfound] at hcoordinate
      rcases List.mem_append.mp hcoordinate with hchain | hfts
      · unfold wotsReveals at hchain
        obtain ⟨l, hl, hchain⟩ := List.mem_flatten.mp hchain
        obtain ⟨lay', rfl⟩ := List.mem_ofFn.mp hl
        obtain ⟨chain', hchain'⟩ := List.mem_ofFn.mp hchain
        simp only [Coordinate.chain.injEq] at hchain'
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hchain'
        have hlay := allSome_some hfound lay'
        have hmsg := hdata.keyMessage lay' _ _ hactive
        rw [hmsg] at hlay
        have hword : ReferenceChoice.word f parameter lay' (treeIndexAt index lay') (leafIndexAt index lay')
            (SignatureWitness.keyMessageValue f parameter seed
              (lay', treeIndexAt index lay', leafIndexAt index lay')) = (found lay').2 := by
          unfold ReferenceChoice.word ReferenceChoice.selection SignatureWitness.keyMessageValue
          rw [hlay]
          rfl
        rw [hword]
      · obtain ⟨l, hl, hfts'⟩ := List.mem_flatten.mp hfts
        obtain ⟨κ, rfl⟩ := List.mem_ofFn.mp hl
        rcases mem_treeReveals hfts' with h | h | h <;> cases h

theorem canonical_signed_eq (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey)
    (hkept : Completeness.KeptCorrect f sk) (message : Message)
    (randomness : Randomness) (signature honest : Signature)
    (hland : Landed (digestIndex (Completeness.digestValue f sk message randomness)))
    (hfinish : evalWithAnswerFn f (Seeded.finishSign sk message randomness) = some honest)
    (hrandomness : honest.randomness = signature.randomness) (counter : Layer → Counter)
    (hchosen : ∀ lay, SignatureWitness.chosenCounter f sk.parameter sk.seed
      (SignatureWitness.index f ⟨sk.root, sk.parameter⟩ message signature) lay = some (counter lay))
    (hcanonical : SignatureWitness.CanonicalOpening f ⟨sk.root, sk.parameter⟩ sk.seed message signature
      counter
      (SignatureWitness.chosenWord f sk.parameter sk.seed
        (SignatureWitness.index f ⟨sk.root, sk.parameter⟩ message signature))) :
    signature = honest := by
  have hindex : SignatureWitness.index f ⟨sk.root, sk.parameter⟩ message honest =
      SignatureWitness.index f ⟨sk.root, sk.parameter⟩ message signature := by
    simp only [SignatureWitness.index, verificationDigest, hrandomness]
  have hcounter : ∀ lay, (honest.layers lay).counter = counter lay := by
    intro lay
    have h := honest_counter f sk message randomness honest hland hfinish lay
    rw [hindex, hchosen lay, Option.some.injEq] at h
    exact h.symm
  obtain ⟨word, href, hhonest⟩ := SignatureWitness.canonical_of_finishSign f sk hkept message randomness honest
    hland hfinish
  rw [hindex] at href
  have hcounterFn : (fun lay => (honest.layers lay).counter) = counter := funext hcounter
  rw [hcounterFn] at hhonest
  have hword : word = SignatureWitness.chosenWord f sk.parameter sk.seed
      (SignatureWitness.index f ⟨sk.root, sk.parameter⟩ message signature) := by
    funext lay
    have hchosenLay := hchosen lay
    obtain ⟨pair, hpair⟩ : ∃ pair, ReferenceChoice.selection f sk.parameter lay
        (SignatureWitness.keyTree (SignatureWitness.index f ⟨sk.root, sk.parameter⟩ message signature) lay)
        (SignatureWitness.keyLeaf (SignatureWitness.index f ⟨sk.root, sk.parameter⟩ message signature) lay)
        (SignatureWitness.canonicalMessage f sk.parameter sk.seed
          (SignatureWitness.index f ⟨sk.root, sk.parameter⟩ message signature) lay) = some pair := by
      cases h : ReferenceChoice.selection f sk.parameter lay
          (SignatureWitness.keyTree (SignatureWitness.index f ⟨sk.root, sk.parameter⟩ message signature) lay)
          (SignatureWitness.keyLeaf (SignatureWitness.index f ⟨sk.root, sk.parameter⟩ message signature) lay)
          (SignatureWitness.canonicalMessage f sk.parameter sk.seed
            (SignatureWitness.index f ⟨sk.root, sk.parameter⟩ message signature) lay) with
      | none => simp [SignatureWitness.chosenCounter, h] at hchosenLay
      | some pair => exact ⟨pair, rfl⟩
    have hpairCounter : pair.1 = counter lay := by
      simpa [SignatureWitness.chosenCounter, hpair] using hchosenLay
    have hencode := ReferenceChoice.firstEncoding_sound f sk.parameter lay _ _ _
      encodingAttemptLimit 0 pair.1 pair.2 hpair
    have href' := href lay
    unfold SignatureWitness.ReferenceCertificate at href'
    rw [hcounter lay, ← hpairCounter] at href'
    have h := href'.symm.trans hencode
    rw [Option.some.injEq] at h
    rw [h]
    unfold SignatureWitness.chosenWord
    rw [ReferenceChoice.word_of_some _ _ _ _ _ _ pair.1 pair.2 hpair]
  rw [hword] at hhonest
  exact SignatureWitness.canonicalOpening_unique f _ sk.seed message signature honest counter _
    hcanonical hhonest hrandomness.symm

omit [ShakeTable] in
theorem cachedDigest_eq (keyOutput : HashOutput) (highs : CoordinateHighs) {remaining : RemainingOutputs} (table : HiddenGraph.Table)
    (cacheF : QueryCache HashSpec) (f : QueryImpl HashSpec Id) (entries : List (HiddenCost.Entry HashInput))
    (hagree : ∀ input, Sum.inl input ∈ entries →
      f input = finalFn (sampleModel keyOutput highs remaining) table cacheF input)
    (hcached : CachedQueries (sampleModel keyOutput highs remaining) table cacheF entries)
    (root : Digest) (message : Message) (signature : Signature)
    (htrace : ∀ input ∈ SignatureWitness.trace f ⟨root, truncateHash keyOutput⟩ message signature,
      Sum.inl input ∈ entries) :
    cachedDigest cacheF (truncateHash keyOutput) root message signature.randomness =
      some (verificationDigest f ⟨root, truncateHash keyOutput⟩ message signature) := by
  have hread :
      cacheF (messageDigestInput (truncateHash keyOutput) root message signature.randomness) =
      some (f (messageDigestInput (truncateHash keyOutput) root message signature.randomness)) := by
    have hentry := htrace _ (digestInputs_mem f ⟨root, truncateHash keyOutput⟩ message signature firstCall)
    have hnot := message_not_row keyOutput highs (remaining := remaining) table root message
      signature.randomness
    have hpair := HiddenRows.pairAnswer_of_pair_none _ table _
      (message_not_pair keyOutput highs (remaining := remaining) (truncateHash keyOutput) root message
        signature.randomness)
    obtain ⟨answer, hanswer⟩ := Option.ne_none_iff_exists'.mp (hcached _ hentry hnot hpair)
    have hfin := finalFn_unparsed keyOutput highs table cacheF _ hnot hpair
    rw [hanswer] at hfin
    rw [hanswer, (hagree _ hentry).trans hfin]
    rfl
  unfold cachedDigest verificationDigest
  simp only [hread]
  unfold Completeness.allSome
  simp only [Option.isSome_some, implies_true, ↓reduceDIte, Option.map_some, Option.get_some, messageDigest, messageDigestCall, oracleHash,
    HasQuery.query, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Completeness.eval_sequenceFin]
  rfl

/-! ### The win implication -/

attribute [local irreducible] ReferenceChoice.selection encodingAttemptLimit

theorem labelMessage_eq (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (table : HiddenGraph.Table)
    (f : QueryImpl HashSpec Id) (seed : MasterSeed)
    (hdata : GraphView.DataCorrect f (truncateHash keyOutput) seed
      (sampleData keyOutput fixed highs remaining))
    (key : OtsKey) (hactive : PrunedGraph.KeyActive key.1 key.2.1 key.2.2) :
    labelMessage (labelsOf (materialT keyOutput fixed highs remaining table)
        (answersT fixed highs remaining table)) key =
      SignatureWitness.keyMessageValue f (truncateHash keyOutput) seed key := by
  have h := hdata.keyMessage key.1 key.2.1 key.2.2 hactive
  unfold labelMessage
  rw [publicData_T]
  exact h

/-- Case analysis: for an answer function consistent with the sample and agreeing with the final
cache on the run's queries, an accepted fresh forgery yields a cached target hit or FORS coverage.
The run starts from any knowledge that holds only fixed coordinates and FORS leaf values. -/
theorem bad_of_accepted (hb : 0 < keptHeight topLayer) (keyOutput : HashOutput) (fixed : HiddenGraph.Table)
    (highs : CoordinateHighs) (remaining : RemainingOutputs) (table : HiddenGraph.Table)
    (htable : tableExtending (knownOf fixed) table = table)
    (results : OtsKey → Option (Counter × Encoding)) (cacheF : QueryCache HashSpec)
    (reveals : List Coordinate) (entries : List (HiddenCost.Entry HashInput))
    (f : QueryImpl HashSpec Id) (seed : MasterSeed)
    (hcons : GraphCorrectness.Consistent f (truncateHash keyOutput) seed
      (labelsOf (materialT keyOutput fixed highs remaining table)
        (answersT fixed highs remaining table)))
    (hbound : GraphCorrectness.BoundaryCorrect (truncateHash keyOutput) seed
      (labelsOf (materialT keyOutput fixed highs remaining table)
        (answersT fixed highs remaining table)))
    (hdata : GraphView.DataCorrect f (truncateHash keyOutput) seed
      (sampleData keyOutput fixed highs remaining))
    (hcoord : GraphView.CoordinatesCorrect f (truncateHash keyOutput) seed table)
    (hfull : fullTable f (truncateHash keyOutput) seed
        (labelsOf (materialT keyOutput fixed highs remaining table)
          (answersT fixed highs remaining table)) =
      compTable keyOutput fixed highs remaining table results)
    (hagree : ∀ input, Sum.inl input ∈ entries →
      f input = finalFn (sampleModel keyOutput highs remaining) table cacheF input)
    (hcached : CachedQueries (sampleModel keyOutput highs remaining) table cacheF entries)
    (known : HiddenReveal.Knowledge Coordinate)
    (hknown : FixedOrValue known)
    (hguess : NoHiddenGuess (sampleModel keyOutput highs remaining) table known reveals entries)
    (forgery : SignedMessage) (log : QueryLog SigningSpec)
    (htrace : ∀ input ∈ SignatureWitness.trace f ⟨(sampleData keyOutput fixed highs remaining).root,
      truncateHash keyOutput⟩ forgery.message forgery.signature, Sum.inl input ∈ entries)
    (hgood : LogGood f (truncateHash keyOutput) seed (sampleData keyOutput fixed highs remaining)
      log reveals)
    (hverify : evalWithAnswerFn f (Concrete.verify ⟨(sampleData keyOutput fixed highs remaining).root,
      truncateHash keyOutput⟩ forgery.message forgery.signature : OracleComp HashSpec Bool) = true)
    (hvalid : SigningTranscript.Valid log) (hnotContains : ¬SigningTranscript.Contains log forgery) :
    CacheMatch.Bad (targets (truncateHash keyOutput)
        (compTable keyOutput fixed highs remaining table results)) cacheF ∨
      ForsCover (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining).root
        (forgery, log, true) reveals cacheF := by
  have hhit : ∀ input ∈ SignatureWitness.trace f ⟨(sampleData keyOutput fixed highs remaining).root,
      truncateHash keyOutput⟩ forgery.message forgery.signature,
      truncateHash (f input) ∈ targets (truncateHash keyOutput)
        (fullTable f (truncateHash keyOutput) seed
          (labelsOf (materialT keyOutput fixed highs remaining table)
            (answersT fixed highs remaining table))) input →
      ¬CacheMatch.Rejected input (f input) →
      CacheMatch.Bad (targets (truncateHash keyOutput)
        (compTable keyOutput fixed highs remaining table results)) cacheF := by
    intro input hinput hmem haccepted
    rw [hfull] at hmem
    exact cached_hit keyOutput fixed highs remaining table htable results cacheF f entries hagree
      hcached input (htrace input hinput) hmem haccepted
  rcases SignatureWitness.accepted_full_classification f ⟨(sampleData keyOutput fixed highs remaining).root,
      truncateHash keyOutput⟩ seed forgery.message forgery.signature hb hdata.root hverify with
    ⟨counter, hchosen, hcanon⟩ | ⟨j, -, htree⟩ | ⟨hland, hexc⟩
  · by_cases hsigned : ∃ entry ∈ log, ∃ honest, entry.2 = some honest ∧ entry.1 = forgery.message ∧
        honest.randomness = forgery.signature.randomness
    · exfalso
      obtain ⟨entry, hentry, honest, hhonest, hmessage, hrandomness⟩ := hsigned
      obtain ⟨randomness, hlandR, hfinish⟩ := hgood.1 entry hentry honest hhonest
      rw [hmessage] at hlandR hfinish
      have heq := canonical_signed_eq f (Completeness.honestKey f seed (truncateHash keyOutput)
        (sampleData keyOutput fixed highs remaining).root 0) (Completeness.keptCorrect_honestKey f _ _ _ _)
        forgery.message randomness
        forgery.signature honest hlandR hfinish hrandomness counter hchosen hcanon
      apply hnotContains
      exact ⟨entry, hentry, hmessage, by rw [hhonest, heq]⟩
    · right
      have hopen := hcanon.2.2
      have hrun := SignatureWitness.verification_fors_run f ⟨(sampleData keyOutput fixed highs
        remaining).root, truncateHash keyOutput⟩ forgery.message forgery.signature
      rcases Fors.Opening.covered_or_hidden f (truncateHash keyOutput) _ seed _
          forgery.signature.fors (revealedSet reveals) _ hopen hrun with
        hcovered | ⟨index, κ, leaf, hnot, hmem⟩
      · refine ⟨hvalid, _, cachedDigest_eq keyOutput highs table cacheF f entries hagree hcached _
          forgery.message forgery.signature htrace, hcanon.1, ?_, hcovered⟩
        intro entry hentry honest hhonest hpair
        exact hsigned ⟨entry, hentry, honest, hhonest, hpair.1, hpair.2⟩
      · exfalso
        rw [← (hcoord.2 index κ leaf).1] at hmem
        exact hnot (by
          simpa only [revealedSet, Finset.mem_filter, Finset.mem_univ, true_and] using
            queried_fleaf_revealed keyOutput highs known hknown table reveals entries hguess
              index κ leaf (htrace _ hmem))
  · left
    obtain ⟨input, hinput, hmem⟩ := treeHit_hit f (truncateHash keyOutput) seed _ hcons hbound _ rfl
      forgery.message forgery.signature j htree
    exact hhit input hinput (graph_targets_subset _ _ _ _ _ hmem) (graph_hit_accepted _ _ _ _ _ _ hmem)
  · have hactive : ∀ lay : Layer, PrunedGraph.KeyActive lay
        (treeIndexAt (SignatureWitness.index f _ forgery.message forgery.signature) lay)
        (leafIndexAt (SignatureWitness.index f _ forgery.message forgery.signature) lay) :=
      fun lay => ⟨_, hland, rfl, rfl⟩
    rcases hexc with ⟨lay, henc | hleafMatch | hchain⟩ | ⟨hforsExc, -⟩
    · left
      have hmsg := labelMessage_eq keyOutput fixed highs remaining table f seed hdata
        (keyAt (SignatureWitness.index f ⟨(sampleData keyOutput fixed highs remaining).root,
          truncateHash keyOutput⟩ forgery.message forgery.signature) lay) (hactive lay)
      obtain ⟨input, hinput, hmem⟩ := encodingMatch_hit f (truncateHash keyOutput) seed
        (labelsOf (materialT keyOutput fixed highs remaining table)
          (answersT fixed highs remaining table))
        (keyAt (SignatureWitness.index f ⟨(sampleData keyOutput fixed highs remaining).root,
          truncateHash keyOutput⟩ forgery.message forgery.signature) lay) _ (by rw [hmsg]; exact henc)
      exact hhit input hinput hmem.1 hmem.2
    · left
      obtain ⟨input, hinput, hmem⟩ := leafOutput_hit f (truncateHash keyOutput) seed _ hcons _ _ _
        (hactive lay) _ hleafMatch
      exact hhit input hinput (graph_targets_subset _ _ _ _ _ hmem) (graph_hit_accepted _ _ _ _ _ _ hmem)
    · rcases Wots.ChainException.hidden_or_output f _ _ _ _ _ _ hchain with
        ⟨chain, step, hlt, hmem⟩ | houtput
      · exfalso
        have hvalue := hcoord.1 _ _ _ (hactive lay) chain ⟨step.val, by have := step.isLt; omega⟩
        rw [← hvalue] at hmem
        have hle := queried_chain_reach keyOutput highs known hknown table reveals entries hguess _ _ _
          (hactive lay)
          (SignatureWitness.chosenWord f (truncateHash keyOutput) seed
            (SignatureWitness.index f _ forgery.message forgery.signature) lay)
          (fun chain position h => revealed_chain_word f _ seed _ log reveals hgood hdata _ _ _ (hactive lay)
            chain position h)
          chain step (htrace _ hmem)
        dsimp only at hlt hle
        omega
      · left
        obtain ⟨input, hinput, hmem⟩ := chainOutput_hit f (truncateHash keyOutput) seed _ hcons _ _ _
          (hactive lay) _ houtput
        exact hhit input hinput (graph_targets_subset _ _ _ _ _ hmem) (graph_hit_accepted _ _ _ _ _ _ hmem)
    · left
      obtain ⟨input, hinput, hmem⟩ := forsException_hit f (truncateHash keyOutput) seed _ hcons _ _ _
        hforsExc
      exact hhit input (SignatureWitness.verification_fors_run f _ forgery.message forgery.signature input hinput)
        (graph_targets_subset _ _ _ _ _ hmem) (graph_hit_accepted _ _ _ _ _ _ hmem)

/-- Prepared answers take priority over a sample function. -/
def preferCache (cache : QueryCache HashSpec) (f : QueryImpl HashSpec Id) : QueryImpl HashSpec Id :=
  fun input => (cache input).getD (f input)

omit [ShakeTable] in
theorem preferCache_agrees (cache : QueryCache HashSpec) (f : QueryImpl HashSpec Id) :
    cache.AgreesWithFn (preferCache cache f) := fun input answer h => by
  simp [preferCache, h]

/-- The outside table read off a final lazy cache. -/
noncomputable def finalTable (keyOutput : HashOutput) (highs : CoordinateHighs) (remaining : RemainingOutputs)
    (table : HiddenGraph.Table) (cacheF : QueryCache HashSpec) : Eager.Table :=
  fun short => finalFn (sampleModel keyOutput highs remaining) table cacheF short.val

omit [ShakeTable] in
theorem encodingInput_short (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (hmessage : Short.ShortMessage message) (counter : Counter) :
    Short.IsShort (Wots.encodingInput parameter lay tree leaf message counter) := by
  unfold Short.ShortMessage at hmessage
  have := two_hashBytes_le
  have := hashBytes_eq
  simp only [Wots.encodingInput, Short.IsShort, Short.bound, Short.tweakableHashInput_length,
    List.length_append, bytesBE_length]
  omega

omit [ShakeTable] in
theorem encoding_preferCache (keyOutput : HashOutput) (highs : CoordinateHighs) {remaining : RemainingOutputs}
    (table : HiddenGraph.Table) (cacheF prepCache : QueryCache HashSpec) (f : QueryImpl HashSpec Id)
    (seed : MasterSeed)
    (hagreeAll : ∀ input, Short.IsShort input → ¬SeedGuess.SeedHit input seed →
      f input = finalFn (sampleModel keyOutput highs remaining) table cacheF input)
    (hgrow : ∀ input answer, prepCache input = some answer → cacheF input = some answer)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput)
    (hmessage : Short.ShortMessage message) (counter : Counter) :
    f (Wots.encodingInput (truncateHash keyOutput) lay tree leaf message counter) =
      preferCache prepCache f (Wots.encodingInput (truncateHash keyOutput) lay tree leaf message counter) := by
  unfold preferCache
  cases hp : prepCache (Wots.encodingInput (truncateHash keyOutput) lay tree leaf message counter) with
  | none => exact (Option.getD_none).symm
  | some answer =>
      rw [Option.getD_some, hagreeAll _ (encodingInput_short _ _ _ _ _ hmessage _)
          (tweakable_not_seedHit _ _ _ seed),
        finalFn_unparsed keyOutput highs table cacheF _
          (encoding_not_row keyOutput highs table lay tree leaf _ counter)
          (encoding_not_pair keyOutput highs table lay tree leaf _ counter),
        hgrow _ _ hp]
      exact Option.getD_some

omit [ShakeTable] in
theorem sampleFn_final (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (table : HiddenGraph.Table)
    (htable : tableExtending (knownOf fixed) table = table)
    (cacheF : QueryCache HashSpec)
    (hstruct : ∀ input answer, structCache (splitMaterial keyOutput highs remaining fixed)
      (splitAnswers highs remaining fixed) input = some answer → cacheF input = some answer)
    (input : HashInput) (hshort : Short.IsShort input) :
    sampleFn (materialT keyOutput fixed highs remaining table)
        (answersT fixed highs remaining table) (finalTable keyOutput highs remaining table cacheF) input =
      finalFn (sampleModel keyOutput highs remaining) table cacheF input := by
  rw [sampleFn_answer keyOutput fixed highs remaining table htable _ input]
  unfold outsideFn
  exact answer_extend_final _ table _ cacheF hstruct input hshort

omit [ShakeTable] in
/-- Win implication: in every non-stopped lazy run of the rich program whose outcome wins the game,
a cached answer hits one of the sample's fixed targets, or the run's reveals cover the FORS openings
of a cached, landed, unsigned forgery digest. The run starts from any knowledge that holds only fixed
coordinates and FORS leaf values. -/
theorem win_implies_bad (hb : 0 < keptHeight topLayer) (adversary : Adversary) (q : Nat) (hq : q < 2 ^ 256)
    (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining))
    (table : HiddenGraph.Table)
    (htable : tableExtending (knownOf fixed) table = table)
    (known : HiddenReveal.Knowledge Coordinate)
    (hknown : FixedOrValue known)
    (outcome : Outcome) (reveals : List Coordinate) (entries : List (HiddenCost.Entry HashInput))
    (cacheF : QueryCache HashSpec)
    (hstop : some (((some outcome, reveals), entries), cacheF) ∈ support
      (HiddenOutside.stopped (sampleModel keyOutput highs remaining) table
        (HiddenCost.erase (HiddenCost.trace (richProgram (Internalize.internalize adversary) q
          (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining))))
        known prepared.2))
    (hwin : outcomeWins outcome = true) :
    CacheMatch.Bad (targets (truncateHash keyOutput)
        (compTable keyOutput fixed highs remaining table prepared.1)) cacheF ∨
      ForsCover (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining).root
        outcome reveals cacheF := by
  let : ShakeTable := SeedModel.materialTable (materialT keyOutput fixed highs remaining table)
  unfold richProgram at hstop
  obtain ⟨hgrow, hrun, hguess⟩ := lazy_support (sampleModel keyOutput highs remaining) table _
    known prepared.2 cacheF _ entries hstop
  obtain ⟨-, hcached⟩ := lazy_cached (sampleModel keyOutput highs remaining) table _
    known prepared.2 cacheF _ entries hstop
  have hOnly : OnlyC (richProgram (Internalize.internalize adversary) q (truncateHash keyOutput)
      (sampleData keyOutput fixed highs remaining)) :=
    OnlyC.withReveals (OnlyC.cap (OnlyC.costGameX _ _ adversary) q)
  unfold richProgram at hOnly
  have hshortE := costRun_entries_short _ table _ hOnly _ hrun
  have hcost := costRun_withReveals_cap_cost _ table _ q _ hrun
  -- a seed off the run's inputs: neither the material's table nor the Keccak-256 oracle depends on it
  obtain ⟨seed, -⟩ := exists_seed_avoiding
    (entries.filterMap fun entry => match entry with | .inl input => some input | .inr _ => none)
    (lt_of_le_of_lt ((ordinary_length_le_cost entries).trans hcost) hq)
  have hstructPrep := (preparation_support _ _ _ prepared hprepared
    (preferCache prepared.2 (sampleFn (materialT keyOutput fixed highs remaining table)
      (answersT fixed highs remaining table) (finalTable keyOutput highs remaining table cacheF)))
    (preferCache_agrees _ _))
  have hstruct : ∀ input answer, structCache (splitMaterial keyOutput highs remaining fixed)
      (splitAnswers highs remaining fixed) input = some answer → cacheF input = some answer :=
    fun input answer h => hgrow input answer (hstructPrep.1 h)
  have hagreeAll := sampleFn_final keyOutput fixed highs remaining table htable cacheF hstruct
  have hagree : ∀ input, Sum.inl input ∈ entries →
      sampleFn (materialT keyOutput fixed highs remaining table)
        (answersT fixed highs remaining table) (finalTable keyOutput highs remaining table cacheF) input =
      finalFn (sampleModel keyOutput highs remaining) table cacheF input :=
    fun input hinput => hagreeAll input (hshortE input hinput)
  set f' := sampleFn (materialT keyOutput fixed highs remaining table)
    (answersT fixed highs remaining table) (finalTable keyOutput highs remaining table cacheF) with hf'
  have hrun' := costRun_support_congr _ f' table _ _ hrun (fun input hinput => (hagree input hinput).symm)
  rw [show withReveals (HiddenCost.cap (costGameX (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining)
      (Internalize.internalize adversary)) q) = richProgram (Internalize.internalize adversary) q (truncateHash keyOutput)
      (sampleData keyOutput fixed highs remaining) from rfl] at hrun'
  have hagreement := SeedModel.materialTable_agreement
    (materialT keyOutput fixed highs remaining table) seed
  have hcons := sample_consistent (materialT keyOutput fixed highs remaining table) seed
    (answersT fixed highs remaining table) (finalTable keyOutput highs remaining table cacheF)
    (SeedModel.materialTable_agreement _ seed)
  have hbound := sample_boundary (materialT keyOutput fixed highs remaining table) seed
    (answersT fixed highs remaining table)
    (SeedModel.materialTable_agreement _ seed)
  have hdata : GraphView.DataCorrect f' (truncateHash keyOutput) seed
      (sampleData keyOutput fixed highs remaining) := by
    have h := GraphView.publicData_correct f' _ seed _ hcons hbound
    rwa [publicData_T] at h
  have hcoord : GraphView.CoordinatesCorrect f' (truncateHash keyOutput) seed table := by
    have h := GraphView.coordinates_correct f' _ seed _ hcons
    have heq := (Reduce.sampleCoordinates_eq (materialT keyOutput fixed highs remaining table) seed
      (answersT fixed highs remaining table) (finalTable keyOutput highs remaining table cacheF)
      (SeedModel.materialTable_agreement _ seed)).trans
      (graphCoordinates_T keyOutput fixed highs remaining table htable)
    unfold Assembly.sampleCoordinates at heq
    rwa [heq] at h
  obtain ⟨hverified, htrace, hgood⟩ := rich_support f' table (Internalize.internalize adversary) q
    (truncateHash keyOutput) seed (sampleData keyOutput fixed highs remaining) hdata hcoord
    outcome reveals entries hrun'
  have hencAgree : ∀ (key : OtsKey) (counter : Counter),
      f' (Wots.encodingInput (truncateHash keyOutput) key.1 key.2.1 key.2.2
        (keyMessages (sampleData keyOutput fixed highs remaining) key) counter) =
      preferCache prepared.2 f' (Wots.encodingInput (truncateHash keyOutput) key.1 key.2.1 key.2.2
        (keyMessages (sampleData keyOutput fixed highs remaining) key) counter) :=
    fun key counter => encoding_preferCache keyOutput highs table cacheF prepared.2 f' seed
      (fun input hshort _ => hagreeAll input hshort) hgrow _ _ _ _
      (shortMessage_keyMessage _ _ _ _) counter
  have hselection := selection_of_agree (truncateHash keyOutput)
    (keyMessages (sampleData keyOutput fixed highs remaining)) prepared.1 f' (preferCache prepared.2 f')
    hstructPrep.2 hencAgree
  have hfull := fullTable_eq keyOutput fixed highs remaining table prepared.1 f' seed hagreement
    hselection
  obtain ⟨forgery, log, verified⟩ := outcome
  simp only [outcomeWins, Bool.and_eq_true, decide_eq_true_eq] at hwin
  obtain ⟨⟨hvalid, hnotContains⟩, rfl⟩ := hwin
  exact bad_of_accepted hb keyOutput fixed highs remaining table htable prepared.1 cacheF reveals entries
    f' seed hcons hbound hdata hcoord hfull hagree hcached known hknown hguess forgery log htrace hgood
    hverified.symm hvalid hnotContains

end leanSphincs.Security.HiddenBridge
