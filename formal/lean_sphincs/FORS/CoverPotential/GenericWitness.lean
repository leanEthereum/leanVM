module

public import FORS.LazyRun.HonestRead
public import FORS.LazyRun.FixedRun
public import FORS.ScanSigner.Scan
public import FORS.Scheme.RandomOracle

-- FORS/Classification/Win.lean
section

@[expose] public section

/-! Deterministic core: a winning non-stopped run of the rich program yields a cached hit of
a fixed target or a covered FORS digest. -/

open OracleComp OracleSpec

namespace FORS.Security.HiddenBridge

variable [Params]

open Concrete Completeness _root_.FORS.Security.Graph GraphCorrectness TargetAssignment HiddenGraph Assembly SeedModel Reduce Eager

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-! ### The honest counter is the canonical one -/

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
    (hland : Landed sk.parameter (digestIndex (Completeness.digestValue f sk message randomness)))
    (hsign : evalWithAnswerFn f (Seeded.finishSign sk message randomness) = some signature)
    (lay : Layer) :
    SignatureWitness.chosenCounter f sk.parameter sk.seed
      (SignatureWitness.index f ⟨sk.root, sk.parameter⟩ message signature) lay =
        some (signature.layers lay).counter := by
  obtain ⟨-, -, hlayers⟩ := Completeness.finishSign_spec f sk message randomness hland hsign
  obtain ⟨hots, -⟩ := Completeness.signLayer_spec f sk _ lay (hlayers lay)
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

variable (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs)

/-- Material of the sample whose hidden coordinates are the table's. -/
noncomputable def materialT (table : HiddenGraph.Table) : SeedModel.Material :=
  splitMaterial parameterOutput highs remaining (mix (truncateHash parameterOutput) fixed table)

noncomputable def answersT (table : HiddenGraph.Table) : CanonicalGraphLabels :=
  splitAnswers highs remaining (mix (truncateHash parameterOutput) fixed table)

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
  | some _ => referenceTable (truncateHash parameterOutput)
      (materialOts (materialT parameterOutput fixed highs remaining table))
      (materialFts (materialT parameterOutput fixed highs remaining table))
      (PrunedGraph.active (truncateHash parameterOutput))
      (PrunedGraph.boundary (truncateHash parameterOutput)
        (materialSurrogates (materialT parameterOutput fixed highs remaining table)))
      (labelsOf (materialT parameterOutput fixed highs remaining table)
        (answersT parameterOutput fixed highs remaining table)) fields
  | none => encTable (truncateHash parameterOutput)
      (keyMessages (sampleData parameterOutput fixed highs remaining)) results fields

/-- The sample's targets away from message-digest inputs. A digest input is unaddressed, but its
bytes parse as an address with a 36-byte payload when its randomizer equals the parsing `PK.seed`;
no hit of the win implication is one. -/
noncomputable def digestFreeTargets (table : HiddenGraph.Table) (results : OtsKey → Option (Counter × Encoding))
    (input : HashInput) : Finset Digest :=
  if ForsSigner.IsMsgInput input then ∅
  else targets (truncateHash parameterOutput) (compTable parameterOutput fixed highs remaining table results) input

end Events

/-- The verifier's message digest of a forgery, read from a cache. -/
def cachedDigest (cache : QueryCache HashSpec) (parameter : PublicParameter) (root : Digest)
    (message : Message) (randomness : Randomness) : Option MessageDigest :=
  (Completeness.allSome (α := fun _ => HashOutput) fun call : DigestCall =>
    cache (messageDigestInput parameter root message randomness call)).map
    truncateMessageDigest

/-- FORS leaves whose secret the run revealed. -/
noncomputable def revealedSet (reveals : List HiddenGraph.Coordinate) : Disclosures := fun index κ =>
  Finset.univ.filter fun leaf => HiddenGraph.Coordinate.fors index κ leaf 0 ∈ reveals

/-- A cached, landed digest of an unsigned message-randomizer pair whose FORS secrets were all
revealed by the run. -/
def ForsCover (parameter : PublicParameter) (root : Digest) (outcome : Outcome)
    (reveals : List HiddenGraph.Coordinate) (cache : QueryCache HashSpec) : Prop :=
  SigningTranscript.Valid outcome.2.1 ∧
  ∃ digest, cachedDigest cache parameter root outcome.1.message outcome.1.signature.randomness = some digest ∧
    Landed parameter (digestIndex digest) ∧
    (∀ entry ∈ outcome.2.1, ∀ signature, entry.2 = some signature →
      ¬(entry.1 = outcome.1.message ∧ signature.randomness = outcome.1.signature.randomness)) ∧
    Covered (revealedSet reveals) (fullDigestView digest)

/-! ### Auxiliary facts for one sample -/

section Aux

variable (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs)

theorem mix_agree_fixed (table : HiddenGraph.Table) :
    ∀ coordinate, KnownCoordinate (truncateHash parameterOutput) coordinate →
      mix (truncateHash parameterOutput) fixed table coordinate = fixed coordinate :=
  fun coordinate h => mix_known _ fixed table coordinate h

theorem graphCoordinates_T (table : HiddenGraph.Table)
    (htable : tableExtending (knownOf (truncateHash parameterOutput) fixed) table = table) :
    graphCoordinates (materialT parameterOutput fixed highs remaining table)
      (answersT parameterOutput fixed highs remaining table) = table := by
  unfold materialT answersT
  rw [graphCoordinates_split, masked_mix, htable]

theorem publicData_T (table : HiddenGraph.Table) (steps : Message → Randomness) :
    GraphView.publicData (labelsOf (materialT parameterOutput fixed highs remaining table)
      (answersT parameterOutput fixed highs remaining table)) steps =
      sampleData parameterOutput fixed highs remaining steps :=
  publicData_agree parameterOutput highs remaining _ fixed steps (mix_agree_fixed parameterOutput fixed table)

/-- Away from the chosen seed's derivations, the consistent preparation is the hidden-row oracle. -/
theorem sampleFn_answer (table : HiddenGraph.Table)
    (htable : tableExtending (knownOf (truncateHash parameterOutput) fixed) table = table)
    (seed : MasterSeed) (outside : Eager.Table) (input : HashInput)
    (hnot : ¬SeedGuess.SeedHit input seed) :
    sampleFn (materialT parameterOutput fixed highs remaining table) seed
        (answersT parameterOutput fixed highs remaining table) outside input =
      HiddenRows.answer (sampleModel parameterOutput highs) table
        (outsideFn (splitMaterial parameterOutput highs remaining fixed)
          (splitAnswers highs remaining fixed) outside) input := by
  rw [Reduce.sampleFn_agree _ _ _ _ _ hnot, graphFn_eq_answer,
    graphCoordinates_T parameterOutput fixed highs remaining table htable]
  unfold sampleModel
  rw [rowModel_answer]
  have hparameter : parameter (materialT parameterOutput fixed highs remaining table) =
      truncateHash parameterOutput := rfl
  rw [hparameter]
  unfold materialT answersT
  rw [answer_congr_high _ _ _ _ (fun address => highs address.outputCoordinate) _
    (fun address hactive => highHalves_split parameterOutput highs remaining _ address hactive)]
  unfold outsideFn
  rw [structCache_agree parameterOutput highs remaining _ fixed (mix_agree_fixed parameterOutput fixed table)]

end Aux

/-- The hidden-row oracle over the structural cache and a table read off a final cache is the
final-cache oracle, on every short input. -/
theorem answer_extend_final {A : Type} (model : HiddenRows.Model HashInput HashOutput A HiddenGraph.Coordinate)
    (table : HiddenGraph.Table) (base cacheF : QueryCache HashSpec)
    (hbase : ∀ input answer, base input = some answer → cacheF input = some answer)
    (input : HashInput) (hshort : Short.IsShort input) :
    HiddenRows.answer model table (extend base (fun short => finalFn model table cacheF short.val)) input =
      finalFn model table cacheF input := by
  have houtside : extend base (fun short => finalFn model table cacheF short.val) input =
      (cacheF input).getD 0 ∨ ∃ query, model.parse input = some query ∧
        query.2 = table (model.incoming query.1) := by
    unfold extend
    cases hb : base input with
    | some answer => left; rw [hbase _ _ hb]; rfl
    | none =>
        simp only [Option.getD_none, hshort, ↓reduceDIte]
        unfold finalFn HiddenRows.answer
        cases hp : model.parse input with
        | none => left; rfl
        | some query =>
            by_cases hmatch : query.2 = table (model.incoming query.1)
            · right; exact ⟨query, rfl, hmatch⟩
            · left; simp [hmatch]
  unfold finalFn HiddenRows.answer
  cases hp : model.parse input with
  | none =>
      rcases houtside with h | ⟨query, hq, _⟩
      · exact h
      · rw [hp] at hq; cases hq
  | some query =>
      simp only [Option.elim_some]
      split_ifs with hmatch
      · rfl
      · rcases houtside with h | ⟨query', hq, hmatch'⟩
        · exact h
        · rw [hp] at hq
          cases hq
          exact absurd hmatch' hmatch

/-- Preparation facts: the structural cache persists, and every key's encoding search result is
the one recorded, for any function agreeing with the prepared cache. -/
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

theorem OnlyC.withReveals {α : Type} {computation : OracleComp GraphView.CostSpec α}
    (h : OnlyC computation) : OnlyC (withReveals computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact OnlyC.pure' _
  | query_bind input next ih =>
      obtain ⟨hinput, hnext⟩ := onlyC_query_bind h
      rw [withReveals_query_bind']
      exact OnlyC.bind (OnlyC.query hinput) (fun value => OnlyC.map _ (ih value (hnext value)))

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

/-- A seed named by none of fewer than 2^256 inputs. -/
theorem exists_seed_avoiding (inputs : List HashInput) (hlength : inputs.length < 2 ^ 256) :
    ∃ seed : MasterSeed, ∀ input ∈ inputs, ¬SeedGuess.SeedHit input seed := by
  let named : Finset MasterSeed := (inputs.filterMap SeedGuess.parseSeed).toFinset
  have hcard : named.card < (Finset.univ : Finset MasterSeed).card := by
    rw [Finset.card_univ]
    calc named.card ≤ (inputs.filterMap SeedGuess.parseSeed).length := List.toFinset_card_le _
      _ ≤ inputs.length := List.length_filterMap_le _ _
      _ < 2 ^ 256 := hlength
      _ = Fintype.card MasterSeed := (HashSig.card_bytes 32).symm
  obtain ⟨seed, -, hseed⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨seed, fun input hinput hhit => hseed ?_⟩
  have hparse := (SeedGuess.parseSeed_eq_some_iff input seed).mpr hhit
  simp only [named, List.mem_toFinset, List.mem_filterMap]
  exact ⟨input, hinput, hparse⟩

/-- A fixed-function run depends only on the function at its recorded ordinary inputs. -/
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
      rcases input with (draw | (bytes | coordinate)) | (amount | honest)
      · exact hanswer
      · have hb := hagree bytes (by simp [HiddenCost.recorded])
        simpa [Stop.fixedCostP, hb] using hanswer
      · exact hanswer
      · exact hanswer
      · exact Empty.elim honest

/-! ### Reachable coordinates of the sample model -/

theorem knownOf_known (parameter : PublicParameter) (fixed : HiddenGraph.Table) (coordinate : Coordinate)
    (value : Digest) (h : knownOf parameter fixed coordinate = some value) :
    KnownCoordinate parameter coordinate := by
  unfold knownOf at h
  rw [QueryCache.toFn_ofFn] at h
  split at h
  · assumption
  · cases h

/-- A reachable FORS secret was revealed: it is neither known nor a row output. -/
theorem reach_fors (parameterOutput : HashOutput) (highs : CoordinateHighs) (fixed : HiddenGraph.Table)
    (reveals : List Coordinate) (coordinate : Coordinate)
    (h : Reach (sampleModel parameterOutput highs) (knownOf (truncateHash parameterOutput) fixed)
      reveals coordinate) :
    ∀ index κ leaf, coordinate = .fors index κ leaf 0 → Coordinate.fors index κ leaf 0 ∈ reveals := by
  induction h with
  | known coordinate value hvalue =>
      intro index κ leaf heq
      subst heq
      have := knownOf_known _ fixed _ value hvalue
      simp [KnownCoordinate] at this
  | reveal coordinate hmem =>
      intro index κ leaf heq
      subst heq
      exact hmem
  | succ address _ _ =>
      intro index κ leaf heq
      cases address <;> simp [sampleModel, rowModel, Address.outputCoordinate] at heq

theorem reach_chain (parameterOutput : HashOutput) (highs : CoordinateHighs) (fixed : HiddenGraph.Table)
    (reveals : List Coordinate) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hactive : PrunedGraph.KeyActive (truncateHash parameterOutput) lay tree leaf) (word : Encoding)
    (hreveals : ∀ (chain : ChainIndex) (position : Digit),
      Coordinate.chain lay tree leaf chain position ∈ reveals → (word chain).val ≤ position.val)
    (coordinate : Coordinate)
    (h : Reach (sampleModel parameterOutput highs) (knownOf (truncateHash parameterOutput) fixed)
      reveals coordinate) :
    ∀ (chain : ChainIndex) (position : Digit),
      coordinate = .chain lay tree leaf chain position → (word chain).val ≤ position.val := by
  induction h with
  | known coordinate value hvalue =>
      intro chain position heq
      subst heq
      rcases knownOf_known _ fixed _ value hvalue with htop | hout
      · have := (word chain).isLt
        simp only [chainLength, winternitzBits] at this htop ⊢
        omega
      · exact (hout hactive).elim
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
    simp only [encode, evalWithAnswerFn_bind, eval_tweakableHash, evalWithAnswerFn_pure]
    rw [show f (tweakableHashInput parameter (.encoding lay tree leaf) (message ++ bytesBE 4 counter)) =
      g (tweakableHashInput parameter (.encoding lay tree leaf) (message ++ bytesBE 4 counter)) from
      h counter]
  intro attempts
  induction attempts with
  | zero => intro start; rfl
  | succ attempts ih =>
      intro start
      simp only [Prefix.firstEncoding, hencode, ih]

theorem digestInputs_mem (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (call : DigestCall) :
    messageDigestInput pk.parameter pk.root message signature.randomness call ∈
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

theorem OnlyC.costGameX (parameter : PublicParameter) (data : GraphView.PublicData) (adversary : Adversary) :
    OnlyC (HiddenBridge.costGameX parameter data (Internalize.internalize adversary)) := by
  unfold HiddenBridge.costGameX HiddenBridge.costRestX
  refine OnlyC.bind (OnlyC.tick _) (fun _ => ?_)
  refine OnlyC.bind ?_ (fun output => ?_)
  · exact OnlyC.costInteraction _ _ _ (Internalize.OnlyAdv.map _ (Internalize.OnlyAdv.internal _ _))
  · exact OnlyC.bind (OnlyC.liftHash (Short.Only.verify _ _ _)) (fun _ => OnlyC.pure' _)

theorem OnlyC.richProgram (adversary : Adversary) (q : Nat) (parameter : PublicParameter)
    (data : GraphView.PublicData) :
    OnlyC (richProgram (Internalize.internalize adversary) q parameter data) :=
  OnlyC.withReveals (OnlyC.cap (OnlyC.costGameX parameter data adversary) q)

theorem sampleModel_parse (parameterOutput : HashOutput) (highs : CoordinateHighs) :
    (sampleModel parameterOutput highs).parse =
      HiddenGraph.parse (truncateHash parameterOutput) (candidateActive (truncateHash parameterOutput)) := by
  simp only [sampleModel, rowModel]

theorem sampleModel_incoming (parameterOutput : HashOutput) (highs : CoordinateHighs) :
    (sampleModel parameterOutput highs).incoming = Address.inputCoordinate := by
  simp only [sampleModel, rowModel]

theorem sampleModel_outgoing (parameterOutput : HashOutput) (highs : CoordinateHighs) :
    (sampleModel parameterOutput highs).outgoing = Address.outputCoordinate := by
  simp only [sampleModel, rowModel]

section Sample

variable (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs) (table : HiddenGraph.Table)
  (htable : tableExtending (knownOf (truncateHash parameterOutput) fixed) table = table)

include htable in
/-- A canonical row input is the prepared graph's canonical input. -/
theorem canonicalRow_input (address : Address) :
    HiddenGraph.input (truncateHash parameterOutput) (address, table address.inputCoordinate) =
      canonicalGraphInput (truncateHash parameterOutput)
        (materialOts (materialT parameterOutput fixed highs remaining table))
        (materialFts (materialT parameterOutput fixed highs remaining table)) address.position
        (labelsOf (materialT parameterOutput fixed highs remaining table)
          (answersT parameterOutput fixed highs remaining table)) := by
  have h := HiddenGraph.coordinates_input (truncateHash parameterOutput)
    (materialOts (materialT parameterOutput fixed highs remaining table))
    (materialFts (materialT parameterOutput fixed highs remaining table))
    (labelsOf (materialT parameterOutput fixed highs remaining table)
      (answersT parameterOutput fixed highs remaining table)) address
  have hcoord := graphCoordinates_T parameterOutput fixed highs remaining table htable
  unfold graphCoordinates at hcoord
  rw [hcoord] at h
  exact h

include htable in
/-- A queried input with a nonempty target set is not a canonical row input. -/
theorem not_canonicalRow_of_target (results : OtsKey → Option (Counter × Encoding)) (input : HashInput)
    (hhit : (targets (truncateHash parameterOutput)
      (compTable parameterOutput fixed highs remaining table results) input).Nonempty) :
    ∀ query, (sampleModel parameterOutput highs).parse input = some query →
      ¬query.2 = table ((sampleModel parameterOutput highs).incoming query.1) := by
  intro query hparse hmatch
  rw [sampleModel_parse] at hparse
  rw [sampleModel_incoming] at hmatch
  obtain ⟨rfl, hactive⟩ := (parse_some_iff _ _ input query).mp hparse
  obtain ⟨address, value⟩ := query
  simp only at hmatch
  subst hmatch
  have hcanonical := canonicalRow_input parameterOutput fixed highs remaining table htable address
  apply Finset.not_nonempty_empty
  convert hhit
  symm
  refine canonical_input_excluded _ _ _ (hashDomainFields address.position.domain)
    ⟨some (canonicalGraphInput (truncateHash parameterOutput)
        (materialOts (materialT parameterOutput fixed highs remaining table))
        (materialFts (materialT parameterOutput fixed highs remaining table)) address.position
        (labelsOf (materialT parameterOutput fixed highs remaining table)
          (answersT parameterOutput fixed highs remaining table))),
      truncateHash (labelsOf (materialT parameterOutput fixed highs remaining table)
        (answersT parameterOutput fixed highs remaining table) address.position)⟩ ⟨_, rfl⟩ ?_ ?_
  · simp only [compTable, (positionAt_some_iff _ address.position).2 rfl]
    exact referenceTable_active _ _ _ _ _ _ address.position hactive
  · exact congrArg some hcanonical.symm

end Sample

/-! ### Unparsed and noncanonical inputs read the final cache -/

theorem parse_tweakable_none (parameter : PublicParameter) (active : Address → Prop) (domain : HashDomain)
    (payload : HashInput) (hdomain : ∀ address : Address, address.position.domain ≠ domain)
    (hrange : domain.InRange) :
    HiddenGraph.parse parameter active (tweakableHashInput parameter domain payload) = none := by
  cases hparse : HiddenGraph.parse parameter active (tweakableHashInput parameter domain payload) with
  | none => rfl
  | some query =>
      obtain ⟨heq, -⟩ := (parse_some_iff parameter active _ query).mp hparse
      have h := tweakableInput_injective heq
      exact (hdomain query.1 (hashFields_injective hrange (Position.domain_inRange _) h.1).symm).elim

theorem finalFn_unparsed (parameterOutput : HashOutput) (highs : CoordinateHighs) (table : HiddenGraph.Table)
    (cacheF : QueryCache HashSpec) (input : HashInput)
    (hnot : ∀ query, (sampleModel parameterOutput highs).parse input = some query →
      ¬query.2 = table ((sampleModel parameterOutput highs).incoming query.1)) :
    finalFn (sampleModel parameterOutput highs) table cacheF input = (cacheF input).getD 0 := by
  unfold finalFn HiddenRows.answer
  cases hparse : (sampleModel parameterOutput highs).parse input with
  | none => rfl
  | some query =>
      simp only [Option.elim_some]
      rw [ite_eq_right (hnot query hparse)]

theorem encoding_not_row (parameterOutput : HashOutput) (highs : CoordinateHighs) (table : HiddenGraph.Table)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) (counter : Counter) :
    ∀ query, (sampleModel parameterOutput highs).parse
      (Wots.encodingInput (truncateHash parameterOutput) lay tree leaf message counter) = some query →
      ¬query.2 = table ((sampleModel parameterOutput highs).incoming query.1) := by
  intro query hparse
  rw [sampleModel_parse, Wots.encodingInput, parse_tweakable_none _ _ _ _
    (fun address => by cases address <;> simp [Address.position, Position.domain]) (by trivial)] at hparse
  cases hparse

theorem message_not_row (parameterOutput : HashOutput) (highs : CoordinateHighs) (table : HiddenGraph.Table)
    (parameter : PublicParameter) (root : Digest) (message : Message) (randomness : Randomness)
    (call : DigestCall) :
    ∀ query, (sampleModel parameterOutput highs).parse
      (messageDigestInput parameter root message randomness call) = some query →
      ¬query.2 = table ((sampleModel parameterOutput highs).incoming query.1) := by
  intro query hparse
  rw [sampleModel_parse] at hparse
  obtain ⟨heq, -⟩ := (parse_some_iff _ _ _ query).mp hparse
  have hrow : messageDigestInput parameter root message randomness call =
      tweakableHashInput (truncateHash parameterOutput) query.1.position.domain (bytesLE 16 query.2) := heq
  exact absurd hrow (messageDigestInput_ne_tweakableHashInput _ _ _ _ _ _ _
    (by rw [bytesLE_length]; omega))

theorem tweakable_not_seedHit (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput)
    (seed : MasterSeed) : ¬SeedGuess.SeedHit (tweakableHashInput parameter domain payload) seed := by
  rintro (⟨parameter', derive, heq⟩ | ⟨d, heq⟩)
  · exact keygenInput_ne_hashInput parameter' parameter derive domain seed payload heq
  · exact keySeedInput_ne_tweakableHashInput seed d parameter domain payload heq

/-- The consistent preparation's targets are the sample's fixed targets. -/
theorem fullTable_eq (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (table : HiddenGraph.Table)
    (results : OtsKey → Option (Counter × Encoding)) (f : QueryImpl HashSpec Id) (seed : MasterSeed)
    (hagreement : SeedModel.PreparedAgreement f seed (materialT parameterOutput fixed highs remaining table))
    (hselection : ∀ key : OtsKey, ReferenceChoice.selection f (truncateHash parameterOutput) key.1 key.2.1
      key.2.2 (keyMessages (sampleData parameterOutput fixed highs remaining) key) = results key) :
    fullTable f (truncateHash parameterOutput) seed
        (labelsOf (materialT parameterOutput fixed highs remaining table)
          (answersT parameterOutput fixed highs remaining table)) =
      compTable parameterOutput fixed highs remaining table results := by
  funext fields
  unfold fullTable compTable
  cases positionAt fields with
  | some position =>
      dsimp only
      unfold graphTable
      have h1 : materialOts (materialT parameterOutput fixed highs remaining table) =
          otsSecrets f (truncateHash parameterOutput) seed :=
        GraphCorrectness.materialOts_eq f seed _ hagreement
      have h2 : materialFts (materialT parameterOutput fixed highs remaining table) =
          ftsSecrets f (truncateHash parameterOutput) seed :=
        GraphCorrectness.materialFts_eq f seed _ hagreement
      have h3 : materialSurrogates (materialT parameterOutput fixed highs remaining table) =
          surrogates f (truncateHash parameterOutput) seed :=
        GraphCorrectness.materialSurrogates_eq f seed _ hagreement
      rw [← h1, ← h2, ← h3]
  | none =>
      dsimp only
      unfold encodingEntry encTable
      refine congrArg (fun g => Option.map g (encodingAt fields)) (funext fun key => ?_)
      have hmsg : labelMessage (labelsOf (materialT parameterOutput fixed highs remaining table)
          (answersT parameterOutput fixed highs remaining table)) key =
          keyMessages (sampleData parameterOutput fixed highs remaining) key := by
        unfold labelMessage keyMessages
        rw [publicData_T]
      rw [hmsg]
      unfold ReferenceChoice.exemptInput ReferenceChoice.target ReferenceChoice.word
      rw [hselection key]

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

/-- A target hit at a recorded, non-canonical query is a cached hit of a fixed target. -/
theorem cached_hit (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (table : HiddenGraph.Table)
    (htable : tableExtending (knownOf (truncateHash parameterOutput) fixed) table = table)
    (results : OtsKey → Option (Counter × Encoding)) (cacheF : QueryCache HashSpec)
    (f : QueryImpl HashSpec Id) (entries : List (HiddenCost.Entry HashInput))
    (hagree : ∀ input, Sum.inl input ∈ entries →
      f input = finalFn (sampleModel parameterOutput highs) table cacheF input)
    (hcached : CachedQueries (sampleModel parameterOutput highs) table cacheF entries)
    (input : HashInput) (hentry : Sum.inl input ∈ entries)
    (hmem : truncateHash (f input) ∈ targets (truncateHash parameterOutput)
      (compTable parameterOutput fixed highs remaining table results) input)
    (hmsg : ¬ForsSigner.IsMsgInput input) :
    CacheMatch.Bad (digestFreeTargets parameterOutput fixed highs remaining table results) cacheF := by
  have hnot := not_canonicalRow_of_target parameterOutput fixed highs remaining table htable
    results input ⟨_, hmem⟩
  obtain ⟨answer, hanswer⟩ := Option.ne_none_iff_exists'.mp (hcached input hentry hnot)
  have hfin := finalFn_unparsed parameterOutput highs table cacheF input hnot
  rw [hanswer] at hfin
  refine ⟨input, answer, hanswer, ?_⟩
  have hvalue : f input = answer := (hagree input hentry).trans hfin
  unfold digestFreeTargets
  rw [ite_eq_right hmsg, ← hvalue]
  exact hmem

/-- A queried honest FORS secret was revealed. -/
theorem queried_fleaf_revealed (parameterOutput : HashOutput) (highs : CoordinateHighs)
    (fixed table : HiddenGraph.Table) (reveals : List Coordinate) (entries : List (HiddenCost.Entry HashInput))
    (hguess : NoHiddenGuess (sampleModel parameterOutput highs) table
      (knownOf (truncateHash parameterOutput) fixed) reveals entries)
    (index : Index) (κ : FTree) (leaf : FLeaf)
    (hmem : Sum.inl (tweakableHashInput (truncateHash parameterOutput) (.forsLeaf index κ leaf)
      (bytesLE 16 (table (.fors index κ leaf 0)))) ∈ entries) :
    Coordinate.fors index κ leaf 0 ∈ reveals := by
  have hparse : (sampleModel parameterOutput highs).parse
      (tweakableHashInput (truncateHash parameterOutput) (.forsLeaf index κ leaf)
        (bytesLE 16 (table (.fors index κ leaf 0)))) =
      some (.fleaf index κ leaf, table (.fors index κ leaf 0)) := by
    rw [sampleModel_parse]
    exact parse_input _ _ (.fleaf index κ leaf, _) trivial
  have hreach := hguess _ hmem _ hparse (by rw [sampleModel_incoming]; rfl)
  rw [sampleModel_incoming] at hreach
  exact reach_fors parameterOutput highs fixed reveals _ hreach index κ leaf rfl

theorem queried_chain_reach (parameterOutput : HashOutput) (highs : CoordinateHighs)
    (fixed table : HiddenGraph.Table) (reveals : List Coordinate) (entries : List (HiddenCost.Entry HashInput))
    (hguess : NoHiddenGuess (sampleModel parameterOutput highs) table
      (knownOf (truncateHash parameterOutput) fixed) reveals entries)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hactive : PrunedGraph.KeyActive (truncateHash parameterOutput) lay tree leaf) (word : Encoding)
    (hreveals : ∀ (chain : ChainIndex) (position : Digit),
      Coordinate.chain lay tree leaf chain position ∈ reveals → (word chain).val ≤ position.val)
    (chain : ChainIndex) (step : ChainStep)
    (hmem : Sum.inl (tweakableHashInput (truncateHash parameterOutput) (.chain lay tree leaf chain step)
      (bytesLE 16 (table (.chain lay tree leaf chain ⟨step.val, by have := step.isLt; omega⟩)))) ∈
        entries) :
    (word chain).val ≤ step.val := by
  have hparse : (sampleModel parameterOutput highs).parse
      (tweakableHashInput (truncateHash parameterOutput) (.chain lay tree leaf chain step)
        (bytesLE 16 (table (.chain lay tree leaf chain ⟨step.val, by have := step.isLt; omega⟩)))) =
      some (.chain lay tree leaf chain step,
        table (.chain lay tree leaf chain ⟨step.val, by have := step.isLt; omega⟩)) := by
    rw [sampleModel_parse]
    exact parse_input _ _ (.chain lay tree leaf chain step, _) hactive
  have hreach := hguess _ hmem _ hparse (by rw [sampleModel_incoming]; rfl)
  rw [sampleModel_incoming] at hreach
  exact reach_chain parameterOutput highs fixed reveals lay tree leaf hactive word hreveals _ hreach chain _ rfl

theorem allSome_some {n : Nat} {α : Fin n → Type} {values : (i : Fin n) → Option (α i)}
    {found : (i : Fin n) → α i} (h : allSome values = some found) (i : Fin n) :
    values i = some (found i) := by
  unfold allSome at h
  split at h
  · rename_i hall
    cases h
    exact (Option.some_get (hall i)).symm
  · cases h

/-- Every revealed chain value of a retained key is at that key's canonical word. -/
theorem revealed_chain_word (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (seed : MasterSeed)
    (data : GraphView.PublicData) (log : QueryLog SigningSpec) (reveals : List Coordinate)
    (hgood : LogGood f parameter seed data log reveals)
    (hdata : GraphView.DataCorrect f parameter seed data)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hactive : PrunedGraph.KeyActive parameter lay tree leaf) (chain : ChainIndex) (position : Digit)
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
        obtain ⟨k, ⟨⟩⟩ := mem_treeReveals hfts'

/-- A canonical opening sharing an honest signature's message and randomizer is that signature. -/
theorem canonical_signed_eq (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey) (message : Message)
    (randomness : Randomness) (signature honest : Signature)
    (hland : Landed sk.parameter (digestIndex (Completeness.digestValue f sk message randomness)))
    (hfinish : evalWithAnswerFn f (Seeded.finishSign sk message randomness) = some honest)
    (hrandomness : honest.randomness = signature.randomness) (counter : Layer → Counter)
    (hchosen : ∀ lay, SignatureWitness.chosenCounter f sk.parameter sk.seed
      (SignatureWitness.index f ⟨sk.root, sk.parameter⟩ message signature) lay = some (counter lay))
    (hcanonical : SignatureWitness.CanonicalOpening f ⟨sk.root, sk.parameter⟩ sk.seed message signature counter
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
  obtain ⟨word, href, hhonest⟩ := SignatureWitness.canonical_of_finishSign f sk message randomness honest
    hland hfinish
  rw [hindex] at href
  have hcounterFn : (fun lay => (honest.layers lay).counter) = counter := funext hcounter
  rw [hcounterFn] at hhonest
  -- the honest word is the chosen word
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

/-- The verifier's digest is read off the final cache. -/
theorem cachedDigest_eq (parameterOutput : HashOutput) (highs : CoordinateHighs) (table : HiddenGraph.Table)
    (cacheF : QueryCache HashSpec) (f : QueryImpl HashSpec Id) (entries : List (HiddenCost.Entry HashInput))
    (hagree : ∀ input, Sum.inl input ∈ entries →
      f input = finalFn (sampleModel parameterOutput highs) table cacheF input)
    (hcached : CachedQueries (sampleModel parameterOutput highs) table cacheF entries)
    (root : Digest) (message : Message) (signature : Signature)
    (htrace : ∀ input ∈ SignatureWitness.trace f ⟨root, truncateHash parameterOutput⟩ message signature,
      Sum.inl input ∈ entries) :
    cachedDigest cacheF (truncateHash parameterOutput) root message signature.randomness =
      some (verificationDigest f ⟨root, truncateHash parameterOutput⟩ message signature) := by
  have hread : ∀ call : DigestCall, cacheF (messageDigestInput (truncateHash parameterOutput) root message
      signature.randomness call) =
      some (f (messageDigestInput (truncateHash parameterOutput) root message signature.randomness call)) := by
    intro call
    have hentry := htrace _ (digestInputs_mem f ⟨root, truncateHash parameterOutput⟩ message signature call)
    have hnot := message_not_row parameterOutput highs table (truncateHash parameterOutput) root message
      signature.randomness call
    obtain ⟨answer, hanswer⟩ := Option.ne_none_iff_exists'.mp (hcached _ hentry hnot)
    have hfin := finalFn_unparsed parameterOutput highs table cacheF _ hnot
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

/-- The label message of a retained key is its canonical message. -/
theorem labelMessage_eq (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (steps : Message → Randomness) (table : HiddenGraph.Table)
    (f : QueryImpl HashSpec Id) (seed : MasterSeed)
    (hdata : GraphView.DataCorrect f (truncateHash parameterOutput) seed
      (sampleData parameterOutput fixed highs remaining steps))
    (key : OtsKey) (hactive : PrunedGraph.KeyActive (truncateHash parameterOutput) key.1 key.2.1 key.2.2) :
    labelMessage (labelsOf (materialT parameterOutput fixed highs remaining table)
        (answersT parameterOutput fixed highs remaining table)) key =
      SignatureWitness.keyMessageValue f (truncateHash parameterOutput) seed key := by
  have h := hdata.keyMessage key.1 key.2.1 key.2.2 hactive
  unfold labelMessage
  rw [publicData_T]
  exact h

/-- **Case analysis.** For any answer function consistent with the sample and agreeing with the
final cache on the run's queries, an accepted fresh forgery yields a cached target hit or FORS
coverage. -/
theorem bad_of_accepted (hb : 0 < keptHeight topLayer) (parameterOutput : HashOutput) (fixed : HiddenGraph.Table)
    (highs : CoordinateHighs) (remaining : RemainingOutputs) (steps : Message → Randomness) (table : HiddenGraph.Table)
    (htable : tableExtending (knownOf (truncateHash parameterOutput) fixed) table = table)
    (results : OtsKey → Option (Counter × Encoding)) (cacheF : QueryCache HashSpec)
    (reveals : List Coordinate) (entries : List (HiddenCost.Entry HashInput))
    (f : QueryImpl HashSpec Id) (seed : MasterSeed)
    (hcons : GraphCorrectness.Consistent f (truncateHash parameterOutput) seed
      (labelsOf (materialT parameterOutput fixed highs remaining table)
        (answersT parameterOutput fixed highs remaining table)))
    (hbound : GraphCorrectness.BoundaryCorrect f (truncateHash parameterOutput) seed
      (labelsOf (materialT parameterOutput fixed highs remaining table)
        (answersT parameterOutput fixed highs remaining table)))
    (hdata : GraphView.DataCorrect f (truncateHash parameterOutput) seed
      (sampleData parameterOutput fixed highs remaining steps))
    (hcoord : GraphView.CoordinatesCorrect f (truncateHash parameterOutput) seed table)
    (hfull : fullTable f (truncateHash parameterOutput) seed
        (labelsOf (materialT parameterOutput fixed highs remaining table)
          (answersT parameterOutput fixed highs remaining table)) =
      compTable parameterOutput fixed highs remaining table results)
    (hagree : ∀ input, Sum.inl input ∈ entries →
      f input = finalFn (sampleModel parameterOutput highs) table cacheF input)
    (hcached : CachedQueries (sampleModel parameterOutput highs) table cacheF entries)
    (hguess : NoHiddenGuess (sampleModel parameterOutput highs) table
      (knownOf (truncateHash parameterOutput) fixed) reveals entries)
    (forgery : Forgery) (log : QueryLog SigningSpec)
    (htrace : ∀ input ∈ SignatureWitness.trace f ⟨(sampleData parameterOutput fixed highs remaining).root,
      truncateHash parameterOutput⟩ forgery.message forgery.signature, Sum.inl input ∈ entries)
    (hgood : LogGood f (truncateHash parameterOutput) seed (sampleData parameterOutput fixed highs remaining steps)
      log reveals)
    (hverify : evalWithAnswerFn f (Concrete.verify ⟨(sampleData parameterOutput fixed highs remaining).root,
      truncateHash parameterOutput⟩ forgery.message forgery.signature : OracleComp HashSpec Bool) = true)
    (hvalid : SigningTranscript.Valid log) (hnotContains : ¬SigningTranscript.Contains log forgery) :
    CacheMatch.Bad (digestFreeTargets parameterOutput fixed highs remaining table results) cacheF ∨
      ForsCover (truncateHash parameterOutput) (sampleData parameterOutput fixed highs remaining).root
        (forgery, log, true) reveals cacheF := by
  have hhit : ∀ input ∈ SignatureWitness.trace f ⟨(sampleData parameterOutput fixed highs remaining).root,
      truncateHash parameterOutput⟩ forgery.message forgery.signature,
      truncateHash (f input) ∈ targets (truncateHash parameterOutput)
        (fullTable f (truncateHash parameterOutput) seed
          (labelsOf (materialT parameterOutput fixed highs remaining table)
            (answersT parameterOutput fixed highs remaining table))) input →
      ¬ForsSigner.IsMsgInput input →
      CacheMatch.Bad (digestFreeTargets parameterOutput fixed highs remaining table results) cacheF := by
    intro input hinput hmem hmsg
    rw [hfull] at hmem
    exact cached_hit parameterOutput fixed highs remaining table htable results cacheF f entries hagree
      hcached input (htrace input hinput) hmem hmsg
  rcases SignatureWitness.accepted_full_classification f ⟨(sampleData parameterOutput fixed highs remaining).root,
      truncateHash parameterOutput⟩ seed forgery.message forgery.signature hb hdata.root hverify with
    ⟨counter, hchosen, hcanon⟩ | ⟨j, -, htree⟩ | ⟨hland, hexc⟩
  · by_cases hsigned : ∃ entry ∈ log, ∃ honest, entry.2 = some honest ∧ entry.1 = forgery.message ∧
        honest.randomness = forgery.signature.randomness
    · exfalso
      obtain ⟨entry, hentry, honest, hhonest, hmessage, hrandomness⟩ := hsigned
      obtain ⟨randomness, hlandR, hfinish⟩ := hgood.1 entry hentry honest hhonest
      rw [hmessage] at hlandR hfinish
      have heq := canonical_signed_eq f ⟨seed, 0, truncateHash parameterOutput,
        (sampleData parameterOutput fixed highs remaining).root⟩ forgery.message randomness
        forgery.signature honest hlandR hfinish hrandomness counter hchosen hcanon
      apply hnotContains
      exact ⟨entry, hentry, hmessage, by rw [hhonest, heq]⟩
    · right
      have hopen := hcanon.2.2
      have hrun := SignatureWitness.verification_fors_run f ⟨(sampleData parameterOutput fixed highs
        remaining).root, truncateHash parameterOutput⟩ forgery.message forgery.signature
      rcases Fors.Opening.covered_or_hidden f (truncateHash parameterOutput) _ seed _
          forgery.signature.fors (revealedSet reveals) _ hopen hrun.bind_left with
        hcovered | ⟨index, κ, leaf, hnot, hmem⟩
      · refine ⟨hvalid, _, cachedDigest_eq parameterOutput highs table cacheF f entries hagree hcached _
          forgery.message forgery.signature htrace, hcanon.1, ?_, hcovered⟩
        intro entry hentry honest hhonest hpair
        exact hsigned ⟨entry, hentry, honest, hhonest, hpair.1, hpair.2⟩
      · exfalso
        rw [← (hcoord.2 index κ leaf).1] at hmem
        exact hnot (by
          simpa only [revealedSet, Finset.mem_filter, Finset.mem_univ, true_and] using
            queried_fleaf_revealed parameterOutput highs fixed table reveals entries hguess
              index κ leaf (htrace _ hmem))
  · left
    obtain ⟨input, hinput, hmem, hmsg⟩ := treeHit_hit f (truncateHash parameterOutput) seed _ hcons hbound _ rfl
      forgery.message forgery.signature j htree
    exact hhit input hinput (graph_targets_subset _ _ _ _ _ hmem) hmsg
  · have hactive : ∀ lay : Layer, PrunedGraph.KeyActive (truncateHash parameterOutput) lay
        (treeIndexAt (SignatureWitness.index f _ forgery.message forgery.signature) lay)
        (leafIndexAt (SignatureWitness.index f _ forgery.message forgery.signature) lay) :=
      fun lay => ⟨_, hland, rfl, rfl⟩
    rcases hexc with ⟨lay, henc | hleafMatch | hchain⟩ | ⟨hforsExc, -⟩
    · left
      have hmsg := labelMessage_eq parameterOutput fixed highs remaining steps table f seed hdata
        (keyAt (SignatureWitness.index f ⟨(sampleData parameterOutput fixed highs remaining).root,
          truncateHash parameterOutput⟩ forgery.message forgery.signature) lay) (hactive lay)
      obtain ⟨input, hinput, hmem, hmsg'⟩ := encodingMatch_hit f (truncateHash parameterOutput) seed
        (labelsOf (materialT parameterOutput fixed highs remaining table)
          (answersT parameterOutput fixed highs remaining table))
        (keyAt (SignatureWitness.index f ⟨(sampleData parameterOutput fixed highs remaining).root,
          truncateHash parameterOutput⟩ forgery.message forgery.signature) lay) _ (by rw [hmsg]; exact henc)
      exact hhit input hinput hmem hmsg'
    · left
      obtain ⟨input, hinput, hmem, hmsg⟩ := leafOutput_hit f (truncateHash parameterOutput) seed _ hcons _ _ _
        (hactive lay) _ hleafMatch
      exact hhit input hinput (graph_targets_subset _ _ _ _ _ hmem) hmsg
    · rcases Wots.ChainException.hidden_or_output f _ _ _ _ _ _ hchain with
        ⟨chain, step, hlt, hmem⟩ | houtput
      · exfalso
        have hvalue := hcoord.1 _ _ _ (hactive lay) chain ⟨step.val, by have := step.isLt; omega⟩
        rw [← hvalue] at hmem
        have hle := queried_chain_reach parameterOutput highs fixed table reveals entries hguess _ _ _
          (hactive lay)
          (SignatureWitness.chosenWord f (truncateHash parameterOutput) seed
            (SignatureWitness.index f _ forgery.message forgery.signature) lay)
          (fun chain position h => revealed_chain_word f _ seed _ log reveals hgood hdata _ _ _ (hactive lay)
            chain position h)
          chain step (htrace _ hmem)
        dsimp only at hlt hle
        omega
      · left
        obtain ⟨input, hinput, hmem, hmsg⟩ := chainOutput_hit f (truncateHash parameterOutput) seed _ hcons _ _ _
          (hactive lay) _ houtput
        exact hhit input hinput (graph_targets_subset _ _ _ _ _ hmem) hmsg
    · left
      obtain ⟨input, hinput, hmem, hmsg⟩ := forsException_hit f (truncateHash parameterOutput) seed _ hcons _ _ _
        hforsExc
      exact hhit input (SignatureWitness.verification_fors_run f _ forgery.message forgery.signature input hinput)
        (graph_targets_subset _ _ _ _ _ hmem) hmsg

/-- Prepared answers take priority over a sample function. -/
def preferCache (cache : QueryCache HashSpec) (f : QueryImpl HashSpec Id) : QueryImpl HashSpec Id :=
  fun input => (cache input).getD (f input)

theorem preferCache_agrees (cache : QueryCache HashSpec) (f : QueryImpl HashSpec Id) :
    cache.AgreesWithFn (preferCache cache f) := fun input answer h => by
  simp [preferCache, h]

/-- The outside table read off a final lazy cache. -/
noncomputable def finalTable (parameterOutput : HashOutput) (highs : CoordinateHighs)
    (table : HiddenGraph.Table) (cacheF : QueryCache HashSpec) : Eager.Table :=
  fun short => finalFn (sampleModel parameterOutput highs) table cacheF short.val

theorem encodingInput_short (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (hmessage : Short.ShortMessage message) (counter : Counter) :
    Short.IsShort (Wots.encodingInput parameter lay tree leaf message counter) := by
  unfold Short.ShortMessage at hmessage
  simp only [Wots.encodingInput, Short.IsShort, Short.bound, tweakableHashInput_length,
    List.length_append, bytesBE_length]
  omega

/-- Encoding inputs read the same value through the prepared cache. -/
theorem encoding_preferCache (parameterOutput : HashOutput) (highs : CoordinateHighs)
    (table : HiddenGraph.Table) (cacheF prepCache : QueryCache HashSpec) (f : QueryImpl HashSpec Id)
    (seed : MasterSeed)
    (hagreeAll : ∀ input, Short.IsShort input → ¬SeedGuess.SeedHit input seed →
      f input = finalFn (sampleModel parameterOutput highs) table cacheF input)
    (hgrow : ∀ input answer, prepCache input = some answer → cacheF input = some answer)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput)
    (hmessage : Short.ShortMessage message) (counter : Counter) :
    f (Wots.encodingInput (truncateHash parameterOutput) lay tree leaf message counter) =
      preferCache prepCache f (Wots.encodingInput (truncateHash parameterOutput) lay tree leaf message counter) := by
  unfold preferCache
  cases hp : prepCache (Wots.encodingInput (truncateHash parameterOutput) lay tree leaf message counter) with
  | none => exact (Option.getD_none).symm
  | some answer =>
      rw [Option.getD_some, hagreeAll _ (encodingInput_short _ _ _ _ _ hmessage _)
          (tweakable_not_seedHit _ _ _ seed),
        finalFn_unparsed parameterOutput highs table cacheF _
          (encoding_not_row parameterOutput highs table lay tree leaf _ counter),
        hgrow _ _ hp]
      exact Option.getD_some

/-- The sample function agrees with the final lazy cache on short, non-seed inputs. -/
theorem sampleFn_final (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (table : HiddenGraph.Table)
    (htable : tableExtending (knownOf (truncateHash parameterOutput) fixed) table = table)
    (cacheF : QueryCache HashSpec) (seed : MasterSeed)
    (hstruct : ∀ input answer, structCache (splitMaterial parameterOutput highs remaining fixed)
      (splitAnswers highs remaining fixed) input = some answer → cacheF input = some answer)
    (input : HashInput) (hshort : Short.IsShort input) (hnot : ¬SeedGuess.SeedHit input seed) :
    sampleFn (materialT parameterOutput fixed highs remaining table) seed
        (answersT parameterOutput fixed highs remaining table) (finalTable parameterOutput highs table cacheF) input =
      finalFn (sampleModel parameterOutput highs) table cacheF input := by
  rw [sampleFn_answer parameterOutput fixed highs remaining table htable seed _ input hnot]
  unfold outsideFn
  exact answer_extend_final _ table _ cacheF hstruct input hshort

end FORS.Security.HiddenBridge
end

end

-- FORS/Classification/Targeting.lean
section

@[expose] public section

/-! Hit inclusion: the sample's fixed targets, read as a `Targeting` of the saturation potential.
Row addresses (chain steps and FORS leaves) target their output coordinate; every other address
keeps a target that does not depend on the hidden table. Prepared cache entries never hit, so a
cached target hit of the win implication, or a correct recorded guess, is a `Hit` for every
state that keeps the prepared cache and every table that agrees with its exposed coordinates. -/

open OracleComp OracleSpec

namespace FORS.Security.HiddenBridge

variable [Params]

open Concrete Completeness _root_.FORS.Security.Graph GraphCorrectness TargetAssignment HiddenGraph Assembly SeedModel Reduce Eager

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-! ### Row addresses of tweak fields -/

theorem address_position_injective {left right : Address} (h : left.position = right.position) :
    left = right := by
  cases left <;> cases right <;> simp_all [Address.position]

theorem address_fields_injective {left right : Address}
    (h : hashDomainFields left.position.domain = hashDomainFields right.position.domain) : left = right :=
  address_position_injective (Position.domain_injective
    (hashFields_injective (Position.domain_inRange _) (Position.domain_inRange _) h))

/-- The row address hashed at these tweak fields, if any. -/
noncomputable def rowAt (fields : TweakFields) : Option Address :=
  if h : ∃ address : Address, hashDomainFields address.position.domain = fields then some h.choose
  else none

theorem rowAt_some_iff (fields : TweakFields) (address : Address) :
    rowAt fields = some address ↔ hashDomainFields address.position.domain = fields := by
  unfold rowAt
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · rintro rfl; exact h.choose_spec
    · intro ha; exact address_fields_injective (h.choose_spec.trans ha.symm)
  · rename_i h
    constructor
    · intro heq; cases heq
    · intro ha; exact (h ⟨address, ha⟩).elim

theorem rowAt_address (address : Address) :
    rowAt (hashDomainFields address.position.domain) = some address :=
  (rowAt_some_iff _ _).2 rfl

theorem not_row_of_rowAt_none (fields : TweakFields) (position : Position)
    (hp : positionAt fields = some position) (hnone : rowAt fields = none) : ¬IsRowPosition position := by
  intro hrow
  have hfields := (positionAt_some_iff fields position).1 hp
  cases position with
  | chain lay tree leaf chainIdx step =>
      have h := rowAt_address (.chain lay tree leaf chainIdx step)
      rw [show (Address.chain lay tree leaf chainIdx step).position = .chain lay tree leaf chainIdx step from rfl,
        hfields, hnone] at h
      cases h
  | fleaf index κ leaf =>
      have h := rowAt_address (.fleaf index κ leaf)
      rw [show (Address.fleaf index κ leaf).position = .fleaf index κ leaf from rfl,
        hfields, hnone] at h
      cases h
  | _ => exact hrow.elim

theorem output_ne_input (address : Address) : address.outputCoordinate ≠ address.inputCoordinate := by
  cases address <;> simp [Address.outputCoordinate, Address.inputCoordinate]

/-! ### Message-digest inputs are not rows

A message-digest input is unaddressed (`messageDigestInput`, 84 bytes). Its bytes still parse as an
address when its randomizer equals the parsing `PK.seed`, with a 36-byte payload, so the targeting
below leaves every digest input untargeted explicitly; no row input has that length. -/

theorem parse_msg_none (parameter : PublicParameter) (active : Address → Prop) (input : HashInput)
    (h : ForsSigner.IsMsgInput input) : HiddenGraph.parse parameter active input = none := by
  obtain ⟨parameter', root, message, randomness, call, rfl⟩ := h
  cases hparse : HiddenGraph.parse parameter active
      (messageDigestInput parameter' root message randomness call) with
  | none => rfl
  | some query =>
      obtain ⟨heq, -⟩ := (parse_some_iff parameter active _ query).mp hparse
      have hrow : messageDigestInput parameter' root message randomness call =
          tweakableHashInput parameter query.1.position.domain (bytesLE 16 query.2) := heq
      exact absurd hrow (messageDigestInput_ne_tweakableHashInput _ _ _ _ _ _ _
        (by rw [bytesLE_length]; omega))

/-! ### Non-row targets do not depend on the hidden table -/

section Agree

variable (parameterOutput : HashOutput) (highs : CoordinateHighs) (remaining : RemainingOutputs)

theorem surrogates_agree (lows lows' : HiddenGraph.Table)
    (hagree : ∀ coordinate, KnownCoordinate (truncateHash parameterOutput) coordinate →
      lows coordinate = lows' coordinate) :
    materialSurrogates (splitMaterial parameterOutput highs remaining lows) =
      materialSurrogates (splitMaterial parameterOutput highs remaining lows') := by
  funext level
  exact congrArg truncateHash (assemble_agree highs remaining _ lows lows' hagree _
    (cellKnown_surrogate _ level))

theorem struct_agree (lows lows' : HiddenGraph.Table)
    (hagree : ∀ coordinate, KnownCoordinate (truncateHash parameterOutput) coordinate →
      lows coordinate = lows' coordinate)
    (position : Position) (hrow : ¬IsRowPosition position) :
    canonicalGraphInput (truncateHash parameterOutput)
        (materialOts (splitMaterial parameterOutput highs remaining lows))
        (materialFts (splitMaterial parameterOutput highs remaining lows)) position
        (labelsOf (splitMaterial parameterOutput highs remaining lows) (splitAnswers highs remaining lows)) =
      canonicalGraphInput (truncateHash parameterOutput)
        (materialOts (splitMaterial parameterOutput highs remaining lows'))
        (materialFts (splitMaterial parameterOutput highs remaining lows')) position
        (labelsOf (splitMaterial parameterOutput highs remaining lows') (splitAnswers highs remaining lows')) ∧
    labelsOf (splitMaterial parameterOutput highs remaining lows) (splitAnswers highs remaining lows) position =
      labelsOf (splitMaterial parameterOutput highs remaining lows') (splitAnswers highs remaining lows')
        position := by
  refine ⟨canonicalGraphInput_struct _ _ _ _ _ _ _ _ hrow fun child hchild => ?_, ?_⟩
  · exact labelsOf_agree parameterOutput highs remaining lows lows' hagree child
      (cellKnown_children _ position hrow child hchild)
  · exact labelsOf_agree parameterOutput highs remaining lows lows' hagree position
      (cellKnown_struct _ position hrow)

end Agree

section Targeting

variable (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs)

theorem mix_agree_mix (table table' : HiddenGraph.Table) :
    ∀ coordinate, KnownCoordinate (truncateHash parameterOutput) coordinate →
      mix (truncateHash parameterOutput) fixed table coordinate =
        mix (truncateHash parameterOutput) fixed table' coordinate :=
  fun coordinate h => (mix_known _ fixed table coordinate h).trans (mix_known _ fixed table' coordinate h).symm

/-- Away from row addresses, the sample's targets are the same for every hidden table. -/
theorem compTable_nonrow (table table' : HiddenGraph.Table) (results : OtsKey → Option (Counter × Encoding))
    (fields : TweakFields) (hrow : rowAt fields = none) :
    compTable parameterOutput fixed highs remaining table results fields =
      compTable parameterOutput fixed highs remaining table' results fields := by
  have hagree := mix_agree_mix parameterOutput fixed table table'
  unfold compTable
  cases hp : positionAt fields with
  | none => rfl
  | some position =>
      dsimp only
      have hnot := not_row_of_rowAt_none fields position hp hrow
      obtain ⟨hinput, hlabel⟩ := struct_agree parameterOutput highs remaining _ _ hagree position hnot
      have hsur := surrogates_agree parameterOutput highs remaining _ _ hagree
      unfold materialT answersT
      simp only [referenceTable, hp]
      rw [hinput, hlabel, hsur]

/-- The kind of a target at given tweak fields: the output coordinate of a row address, or the
table-independent target of every other address. -/
noncomputable def kindAt (results : OtsKey → Option (Counter × Encoding)) (fields : TweakFields) :
    HiddenDebt.TargetKind Coordinate :=
  (rowAt fields).elim
    ((compTable parameterOutput fixed highs remaining fixed results fields).elim .none
      fun entry => .fixed entry.value)
    fun address => .hidden address.outputCoordinate

/-- The target kind of an input, read from its tweak fields; none at a message-digest input. -/
noncomputable def sampleKind (results : OtsKey → Option (Counter × Encoding)) (input : HashInput) :
    HiddenDebt.TargetKind Coordinate :=
  if ForsSigner.IsMsgInput input then .none
  else (parseFields (truncateHash parameterOutput) input).elim .none
    (kindAt parameterOutput fixed highs remaining results)

/-- The targeting of one sample and preparation. -/
noncomputable def sampleTargeting (results : OtsKey → Option (Counter × Encoding)) :
    HiddenDebt.Targeting HashInput HashOutput Coordinate where
  trunc := truncateHash
  kind := sampleKind parameterOutput fixed highs remaining results
  digest := ForsSigner.IsMsgInput

theorem sampleTargeting_kind_eq (results : OtsKey → Option (Counter × Encoding)) :
    (sampleTargeting parameterOutput fixed highs remaining results).kind =
      sampleKind parameterOutput fixed highs remaining results := rfl

theorem sampleTargeting_kind (results : OtsKey → Option (Counter × Encoding)) (input : HashInput)
    (fields : TweakFields) (hmsg : ¬ForsSigner.IsMsgInput input)
    (hf : parseFields (truncateHash parameterOutput) input = some fields) :
    (sampleTargeting parameterOutput fixed highs remaining results).kind input =
      kindAt parameterOutput fixed highs remaining results fields := by
  rw [sampleTargeting_kind_eq]
  unfold sampleKind
  rw [ite_eq_right hmsg, hf]
  exact Option.elim_some _ _ _

theorem kindAt_row (results : OtsKey → Option (Counter × Encoding)) (fields : TweakFields) (address : Address)
    (hr : rowAt fields = some address) :
    kindAt parameterOutput fixed highs remaining results fields = .hidden address.outputCoordinate := by
  unfold kindAt
  rw [hr]
  exact Option.elim_some _ _ _

theorem kindAt_nonrow (results : OtsKey → Option (Counter × Encoding)) (fields : TweakFields)
    (hr : rowAt fields = none) :
    kindAt parameterOutput fixed highs remaining results fields =
      (compTable parameterOutput fixed highs remaining fixed results fields).elim .none
        fun entry => .fixed entry.value := by
  unfold kindAt
  rw [hr]
  exact Option.elim_none _ _

theorem sampleTargeting_msg (results : OtsKey → Option (Counter × Encoding)) (input : HashInput)
    (h : ForsSigner.IsMsgInput input) :
    (sampleTargeting parameterOutput fixed highs remaining results).kind input = .none := by
  rw [sampleTargeting_kind_eq]
  unfold sampleKind
  exact ite_eq_left h

theorem sampleTargeting_compatible (results : OtsKey → Option (Counter × Encoding)) :
    HiddenDebt.Compatible (sampleTargeting parameterOutput fixed highs remaining results)
      (sampleModel parameterOutput highs) where
  row := by
    intro bytes query hparse
    by_cases hmsg : ForsSigner.IsMsgInput bytes
    · rw [sampleTargeting_msg parameterOutput fixed highs remaining results bytes hmsg]
      intro h
      cases h
    rw [sampleModel_parse] at hparse
    rw [sampleModel_incoming]
    obtain ⟨rfl, -⟩ := (parse_some_iff _ _ bytes query).1 hparse
    have hf : parseFields (truncateHash parameterOutput) (HiddenGraph.input (truncateHash parameterOutput) query) =
        some (hashDomainFields query.1.position.domain) := parseFields_tweakable _ _ _
    rw [sampleTargeting_kind parameterOutput fixed highs remaining results _ _ hmsg hf,
      kindAt_row parameterOutput fixed highs remaining results _ query.1 (rowAt_address query.1)]
    intro heq
    exact output_ne_input query.1 (HiddenDebt.TargetKind.hidden.inj heq)
  digestKind := fun bytes h => sampleTargeting_msg parameterOutput fixed highs remaining results bytes h
  digestParse := fun bytes h => by
    rw [sampleModel_parse]
    exact parse_msg_none _ _ bytes h

theorem boundary_row (parameter : PublicParameter) (surrogates : Fin maxLayerHeight → Digest) (address : Address) :
    PrunedGraph.boundary parameter surrogates address.position = none := by
  cases address <;> rfl

/-- Every target of the sample at an input other than a message-digest input is the fixed target of
its kind, or the table value of its hidden coordinate. -/
theorem target_kind (table : HiddenGraph.Table)
    (htable : tableExtending (knownOf (truncateHash parameterOutput) fixed) table = table)
    (results : OtsKey → Option (Counter × Encoding)) (input : HashInput) (value : Digest)
    (hmsg : ¬ForsSigner.IsMsgInput input)
    (hmem : value ∈ targets (truncateHash parameterOutput)
      (compTable parameterOutput fixed highs remaining table results) input) :
    (sampleTargeting parameterOutput fixed highs remaining results).kind input = .fixed value ∨
      ∃ coordinate, (sampleTargeting parameterOutput fixed highs remaining results).kind input =
        .hidden coordinate ∧ value = table coordinate := by
  unfold targets at hmem
  cases hf : parseFields (truncateHash parameterOutput) input with
  | none =>
      rw [hf] at hmem
      exact absurd hmem (Finset.notMem_empty _)
  | some fields =>
      rw [hf] at hmem
      dsimp only at hmem
      cases he : compTable parameterOutput fixed highs remaining table results fields with
      | none =>
          rw [he] at hmem
          exact absurd hmem (Finset.notMem_empty _)
      | some entry =>
          rw [he] at hmem
          dsimp only at hmem
          have hvalue : value = entry.value := by
            split_ifs at hmem
            · exact absurd hmem (Finset.notMem_empty _)
            · exact Finset.mem_singleton.1 hmem
          subst hvalue
          rw [sampleTargeting_kind parameterOutput fixed highs remaining results input fields hmsg hf]
          cases hr : rowAt fields with
          | none =>
              left
              rw [kindAt_nonrow parameterOutput fixed highs remaining results fields hr,
                ← compTable_nonrow parameterOutput fixed highs remaining table fixed results fields hr, he]
              exact Option.elim_some _ _ _
          | some address =>
              right
              refine ⟨address.outputCoordinate, kindAt_row parameterOutput fixed highs remaining results fields
                address hr, ?_⟩
              have hfields := (rowAt_some_iff fields address).1 hr
              subst hfields
              by_cases hactive : PrunedGraph.active (truncateHash parameterOutput) address.position
              · have hentry : compTable parameterOutput fixed highs remaining table results
                    (hashDomainFields address.position.domain) =
                    some ⟨some (canonicalGraphInput (truncateHash parameterOutput)
                        (materialOts (materialT parameterOutput fixed highs remaining table))
                        (materialFts (materialT parameterOutput fixed highs remaining table)) address.position
                        (labelsOf (materialT parameterOutput fixed highs remaining table)
                          (answersT parameterOutput fixed highs remaining table))),
                      truncateHash (labelsOf (materialT parameterOutput fixed highs remaining table)
                        (answersT parameterOutput fixed highs remaining table) address.position)⟩ := by
                  simp only [compTable, (positionAt_some_iff _ address.position).2 rfl]
                  exact referenceTable_active _ _ _ _ _ _ address.position hactive
                rw [hentry, Option.some.injEq] at he
                subst he
                have hc := congrFun (graphCoordinates_T parameterOutput fixed highs remaining table htable)
                  address.outputCoordinate
                unfold graphCoordinates at hc
                rw [coordinates_outgoing] at hc
                exact hc
              · exfalso
                have hnone : compTable parameterOutput fixed highs remaining table results
                    (hashDomainFields address.position.domain) = none := by
                  simp only [compTable, (positionAt_some_iff _ address.position).2 rfl]
                  unfold referenceTable
                  rw [(positionAt_some_iff _ address.position).2 rfl]
                  dsimp only
                  rw [ite_eq_right hactive, boundary_row]
                  exact Option.map_none _
                rw [hnone] at he
                cases he

end Targeting

/-! ### The prepared cache never hits -/

theorem queriedInputs_sequenceFin_mem {α : Type} (f : QueryImpl HashSpec Id) :
    ∀ {n : Nat} (computation : Fin n → OracleComp HashSpec α) {input : HashInput},
      input ∈ queriedInputs f (Concrete.sequenceFin computation) →
        ∃ index, input ∈ queriedInputs f (computation index)
  | 0, computation, input, h => by
      rw [Concrete.sequenceFin, queriedInputs_pure] at h
      exact absurd h List.not_mem_nil
  | n + 1, computation, input, h => by
      rw [Concrete.sequenceFin, queriedInputs_bind, List.mem_append] at h
      rcases h with h0 | hrest
      · exact ⟨0, h0⟩
      · rw [queriedInputs_bind, queriedInputs_pure, List.append_nil] at hrest
        obtain ⟨index, hindex⟩ := queriedInputs_sequenceFin_mem f (fun index : Fin n => computation index.succ) hrest
        exact ⟨index.succ, hindex⟩

/-- **Preparation-cache cleanliness.** No prepared entry hits the sample's targets, whatever the
hidden table. -/
theorem prepared_clean (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation parameterOutput fixed highs remaining))
    (table : HiddenGraph.Table) (input : HashInput) (answer : HashOutput)
    (hcache : prepared.2 input = some answer) :
    truncateHash answer ∉ targets (truncateHash parameterOutput)
      (compTable parameterOutput fixed highs remaining table prepared.1) input := by
  obtain ⟨f, hf⟩ := QueryCache.exists_agreesWithFn prepared.2
  have hsearch := (preparation_support _ _ _ prepared hprepared f hf).2
  rcases Graph.hash_cache_origin _ _ prepared.1 prepared.2 hprepared f hf input answer hcache with
    hstruct | hquery
  · -- a structural canonical input, exempt from its own target
    have hagree : ∀ coordinate, KnownCoordinate (truncateHash parameterOutput) coordinate →
        mix (truncateHash parameterOutput) fixed table coordinate = fixed coordinate :=
      fun coordinate h => mix_known _ fixed table coordinate h
    obtain ⟨position, hmem, rfl⟩ : ∃ position ∈ graphOrder (structActive (truncateHash parameterOutput)),
        input = canonicalGraphInput (truncateHash parameterOutput)
          (materialOts (splitMaterial parameterOutput highs remaining fixed))
          (materialFts (splitMaterial parameterOutput highs remaining fixed)) position
          (labelsOf (splitMaterial parameterOutput highs remaining fixed) (splitAnswers highs remaining fixed)) := by
      by_contra hno
      push Not at hno
      have hnone := programGraphCache_empty_none (truncateHash parameterOutput)
        (materialOts (splitMaterial parameterOutput highs remaining fixed))
        (materialFts (splitMaterial parameterOutput highs remaining fixed))
        (labelsOf (splitMaterial parameterOutput highs remaining fixed) (splitAnswers highs remaining fixed))
        _ input hno
      unfold structCache at hstruct
      rw [splitMaterial_parameter, hnone] at hstruct
      cases hstruct
    obtain ⟨hactive, hrow⟩ := (mem_graphOrder _ _).mp hmem
    obtain ⟨hinput, -⟩ := struct_agree parameterOutput highs remaining _ _ hagree position hrow
    have hentry : compTable parameterOutput fixed highs remaining table prepared.1
        (hashDomainFields position.domain) =
        some ⟨some (canonicalGraphInput (truncateHash parameterOutput)
            (materialOts (materialT parameterOutput fixed highs remaining table))
            (materialFts (materialT parameterOutput fixed highs remaining table)) position
            (labelsOf (materialT parameterOutput fixed highs remaining table)
              (answersT parameterOutput fixed highs remaining table))),
          truncateHash (labelsOf (materialT parameterOutput fixed highs remaining table)
            (answersT parameterOutput fixed highs remaining table) position)⟩ := by
      simp only [compTable, (positionAt_some_iff _ position).2 rfl]
      exact referenceTable_active _ _ _ _ _ _ position hactive
    have hempty : targets (truncateHash parameterOutput)
        (compTable parameterOutput fixed highs remaining table prepared.1)
        (canonicalGraphInput (truncateHash parameterOutput)
          (materialOts (splitMaterial parameterOutput highs remaining fixed))
          (materialFts (splitMaterial parameterOutput highs remaining fixed)) position
          (labelsOf (splitMaterial parameterOutput highs remaining fixed) (splitAnswers highs remaining fixed))) =
        ∅ :=
      canonical_input_excluded _ _ _ (hashDomainFields position.domain) _ ⟨_, rfl⟩ hentry
        (congrArg some hinput)
    rw [hempty]
    exact Finset.notMem_empty _
  · -- an encoding search query: rejected, or the exempt successful trial
    have hquery' : input ∈ queriedInputs f (Concrete.sequenceFin fun lay : Layer =>
        Concrete.sequenceFin fun tree : TreeIndex => Concrete.sequenceFin fun leaf : LeafIndex =>
          ReferenceChoice.search (truncateHash parameterOutput) lay tree leaf
            (keyMessages (sampleData parameterOutput fixed highs remaining) (lay, tree, leaf))
            encodingAttemptLimit 0) := by
      unfold searchAll at hquery
      rw [queriedInputs_bind, queriedInputs_pure, List.append_nil] at hquery
      exact hquery
    obtain ⟨lay, h1⟩ := queriedInputs_sequenceFin_mem f _ hquery'
    obtain ⟨tree, h2⟩ := queriedInputs_sequenceFin_mem f _ h1
    obtain ⟨leaf, hleaf⟩ := queriedInputs_sequenceFin_mem f _ h2
    have hanswer : f input = answer := hf hcache
    rw [← hanswer]
    refine ReferenceChoice.search_targets_empty_or_miss f _ lay tree leaf _ _ ?_ input hleaf
    have hsel : ReferenceChoice.selection f (truncateHash parameterOutput) lay tree leaf
        (keyMessages (sampleData parameterOutput fixed highs remaining) (lay, tree, leaf)) =
          prepared.1 (lay, tree, leaf) := hsearch (lay, tree, leaf)
    have hpos : positionAt (hashDomainFields (.encoding lay tree leaf)) = none :=
      encoding_positionAt (lay, tree, leaf)
    have hat : encodingAt (hashDomainFields (.encoding lay tree leaf)) = some (lay, tree, leaf) :=
      encodingAt_encoding (lay, tree, leaf)
    unfold compTable
    rw [hpos]
    dsimp only
    unfold encTable
    rw [hat, Option.map_some]
    unfold ReferenceChoice.exemptInput ReferenceChoice.target ReferenceChoice.word
    rw [hsel]

/-! ### Hit inclusion -/

theorem hit_of_debt {tg : HiddenDebt.Targeting HashInput HashOutput Coordinate}
    {initial : QueryCache HashSpec} {table : HiddenGraph.Table}
    {state : HiddenDebt.DebtState HashInput HashOutput Coordinate} (hagree : HiddenDebt.Agrees state.known table)
    (coordinate : Coordinate) (h : table coordinate ∈ HiddenDebt.debts tg initial state coordinate) :
    HiddenDebt.Hit tg initial table state := by
  cases hk : state.known coordinate with
  | none => exact Or.inr ⟨coordinate, hk, h⟩
  | some value =>
      have hv : table coordinate = value := hagree coordinate value hk
      exact Or.inl (Or.inr ⟨coordinate, value, hk, hv ▸ h⟩)

/-- **Hit inclusion.** For the sample's targeting, a correct recorded guess or a cached hit of the
sample's fixed targets is a saturation `Hit`, for every state keeping the prepared cache and
agreeing with the table. -/
theorem sampleTargeting_hit (parameterOutput : HashOutput) (fixed : HiddenGraph.Table)
    (highs : CoordinateHighs) (remaining : RemainingOutputs)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation parameterOutput fixed highs remaining))
    (table : HiddenGraph.Table)
    (htable : tableExtending (knownOf (truncateHash parameterOutput) fixed) table = table)
    (s : HiddenDebt.DebtState HashInput HashOutput HiddenGraph.Coordinate)
    (hprep : HiddenDebt.Prepared prepared.2 s) (hagree : HiddenDebt.Agrees s.known table)
    (hbad : HiddenDebt.CorrectGuess table s ∨
      CacheMatch.Bad (digestFreeTargets parameterOutput fixed highs remaining table prepared.1) s.cache) :
    HiddenDebt.Hit (sampleTargeting parameterOutput fixed highs remaining prepared.1) prepared.2 table s := by
  rcases hbad with ⟨guess, hguess, hcorrect⟩ | ⟨input, answer, hcache, hmem⟩
  · refine hit_of_debt hagree guess.1 (Or.inl ?_)
    change (guess.1, table guess.1) ∈ s.guesses
    rw [hcorrect]
    exact hguess
  · unfold digestFreeTargets at hmem
    split_ifs at hmem with hmsg
    · exact absurd hmem (Finset.notMem_empty _)
    cases hinit : prepared.2 input with
    | some old =>
        exfalso
        have hsame := hprep input old hinit
        rw [hcache, Option.some.injEq] at hsame
        subst hsame
        exact prepared_clean parameterOutput fixed highs remaining prepared hprepared table input answer hinit hmem
    | none =>
        rcases target_kind parameterOutput fixed highs remaining table htable prepared.1 input _ hmsg hmem with
          hfixed | ⟨coordinate, hhidden, hvalue⟩
        · exact Or.inl (Or.inl ⟨input, answer, _, hcache, hinit, hfixed, rfl⟩)
        · exact hit_of_debt hagree coordinate (Or.inr ⟨input, answer, hcache, hinit, hhidden, hvalue⟩)

set_option linter.unusedVariables false in
/-- **A targeting for the saturation bound** that covers the win implication's cached hits: its
kind map is compatible with the sample's row model, message-digest inputs are untargeted digest
queries, and a correct guess or cached target hit away from the digest inputs is a saturation
`Hit`. -/
theorem exists_targeting (hb : 0 < keptHeight topLayer) (parameterOutput : HashOutput) (fixed : HiddenGraph.Table)
    (highs : CoordinateHighs) (remaining : RemainingOutputs)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation parameterOutput fixed highs remaining)) :
    ∃ tg : HiddenDebt.Targeting HashInput HashOutput HiddenGraph.Coordinate,
      tg.trunc = truncateHash ∧
      HiddenDebt.Compatible tg (sampleModel parameterOutput highs) ∧
      (∀ x, ForsSigner.IsMsgInput x → tg.kind x = .none ∧ tg.digest x) ∧
      ∀ (table : HiddenGraph.Table),
        tableExtending (knownOf (truncateHash parameterOutput) fixed) table = table →
        ∀ (s : HiddenDebt.DebtState HashInput HashOutput HiddenGraph.Coordinate),
          HiddenDebt.Prepared prepared.2 s → HiddenDebt.Agrees s.known table →
          (HiddenDebt.CorrectGuess table s ∨
            CacheMatch.Bad (digestFreeTargets parameterOutput fixed highs remaining table prepared.1) s.cache) →
          HiddenDebt.Hit tg prepared.2 table s :=
  ⟨sampleTargeting parameterOutput fixed highs remaining prepared.1, rfl,
    sampleTargeting_compatible parameterOutput fixed highs remaining prepared.1,
    fun x hx => ⟨sampleTargeting_msg parameterOutput fixed highs remaining prepared.1 x hx, hx⟩,
    fun table htable s hprep hagree hbad =>
      sampleTargeting_hit parameterOutput fixed highs remaining prepared hprepared table htable s hprep hagree hbad⟩

/-- Truncating a uniform hash output is uniform, for any targeting comparing by `truncateHash`. -/
theorem uniformTruncation_of_trunc (tg : HiddenDebt.Targeting HashInput HashOutput HiddenGraph.Coordinate)
    (h : tg.trunc = truncateHash) : HiddenDebt.UniformTruncation tg := by
  unfold HiddenDebt.UniformTruncation
  rw [h]
  exact evalDist_truncateHash_uniform

/-! ### Extending knowledge -/

theorem tableExtending_of_extends (known known' : HiddenReveal.Knowledge Coordinate)
    (h : ∀ coordinate value, known coordinate = some value → known' coordinate = some value)
    (fresh : HiddenGraph.Table) :
    tableExtending known (tableExtending known' fresh) = tableExtending known' fresh := by
  funext coordinate
  cases hk : known coordinate with
  | none => simp [tableExtending, hk]
  | some value => simp [tableExtending, hk, h coordinate value hk]

end FORS.Security.HiddenBridge
end

end

-- FORS/CoverPotential/Basic.lean
section

@[expose] public section

/-! Ingredients of the FORS potential of the lazy run. Every cached landed message-randomizer pair
is an item; the unsigned ones are candidates. A pair owns one digest block per call
(`digestCalls` of them): the block of `firstCall` alone decides landing (always, for a full key:
`landed_full`), while the kept view needs them all. This file defines the pairs, their views, the
item and disclosure invariants, the final value (a FORS cover) and proves the facts about fresh pairs,
ordinary queries and signing calls that the one-coin potentials of `CoverPotential/OneCoin` and
`CoverPotential/GenericWitness` build on. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.ForsPotential

variable [Params]

open FORS.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner FORS.Base.Domination

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- A message and a randomizer. -/
abbrev Pair := Message × Randomness

abbrev State := DebtState HashInput HashOutput Coordinate

noncomputable instance viewInhabited : Inhabited View := ⟨(⟨0, Nat.two_pow_pos _⟩, fun _ => ⟨0, Nat.two_pow_pos _⟩)⟩

section Defs

variable (parameter : PublicParameter) (data : PublicData)

/-- The digest block of one call of a pair. -/
abbrev pblk (p : Pair) (call : DigestCall) : HashInput := GraphView.pblk parameter data p.1 p.2 call

/-- The calls of one pair query distinct blocks (`GraphView.pblk_injective`). -/
theorem pblk_call_injective (p : Pair) : Function.Injective (pblk parameter data p) :=
  GraphView.pblk_injective parameter data p.1 p.2

theorem pblk_injective {p q : Pair} {call call' : DigestCall}
    (h : pblk parameter data p call = pblk parameter data q call') : p = q ∧ call = call' := by
  obtain ⟨-, -, hm, hρ, hcall⟩ := Security.messageDigestInput_injective h
  exact ⟨Prod.ext hm hρ, hcall⟩

theorem pblk_ne_of_ne {p q : Pair} (h : p ≠ q) (call call' : DigestCall) :
    pblk parameter data p call ≠ pblk parameter data q call' := fun heq =>
  h (pblk_injective parameter data heq).1

/-- The blocks of a pair, read through `GraphView.pcache`, when every call is cached. -/
theorem pcache_of_cached {s : State} {p : Pair} {u : DigestCall → HashOutput}
    (h : ∀ call, s.cache (pblk parameter data p call) = some (u call)) :
    pcache parameter data p.1 s p.2 = some u :=
  allSome_of_eq _ u h

theorem cached_of_pcache {s : State} {p : Pair} {u : DigestCall → HashOutput}
    (h : pcache parameter data p.1 s p.2 = some u) (call : DigestCall) :
    s.cache (pblk parameter data p call) = some (u call) :=
  HiddenBridge.allSome_some h call

theorem first_of_pcache {s : State} {mes : Message} {ρ : Randomness} {u : DigestCall → HashOutput}
    (h : pcache parameter data mes s ρ = some u) : s.cache (blk parameter data mes ρ) = some (u firstCall) :=
  HiddenBridge.allSome_some h firstCall

/-- A value read from the blocks of a pair only grows when a fresh input is stored: either the
blocks are not all cached yet, or the store misses every one of them. -/
theorem pcache_elim_store_mono (mes : Message) (ρ : Randomness) (s : State) (y : HashInput)
    (v : HashOutput) (hy : s.cache y = none) (g : (DigestCall → HashOutput) → ℝ≥0∞) :
    (pcache parameter data mes s ρ).elim 0 g ≤ (pcache parameter data mes (s.store y v) ρ).elim 0 g := by
  cases hc : pcache parameter data mes s ρ with
  | none => exact bot_le
  | some u =>
      have hall := cached_of_pcache (p := (mes, ρ)) parameter data hc
      have hstore : ∀ call, (s.store y v).cache (pblk parameter data (mes, ρ) call) = some (u call) := by
        intro call
        have hne : pblk parameter data (mes, ρ) call ≠ y := by
          intro heq
          have hcall := hall call
          rw [heq, hy] at hcall
          cases hcall
        rw [store_cache_ne s y _ hne v]
        exact hall call
      rw [pcache_of_cached (p := (mes, ρ)) parameter data hstore]

theorem pcache_congr {s s' : State} {p : Pair}
    (h : ∀ call, s'.cache (pblk parameter data p call) = s.cache (pblk parameter data p call)) :
    pcache parameter data p.1 s' p.2 = pcache parameter data p.1 s p.2 :=
  congrArg _ (funext h)

/-- The kept view of a pair whose blocks are all cached. -/
noncomputable def pview (s : State) (p : Pair) : View :=
  (pcache parameter data p.1 s p.2).elim default viewOf

theorem pview_congr {s s' : State} {p : Pair}
    (h : ∀ call, s'.cache (pblk parameter data p call) = s.cache (pblk parameter data p call)) :
    pview parameter data s' p = pview parameter data s p := by
  unfold pview
  rw [pcache_congr parameter data h]

/-- The block of the first call of the pair is cached and lands. -/
def LandedIn (s : State) (p : Pair) : Prop :=
  ∃ u0, s.cache (pblk parameter data p firstCall) = some u0 ∧ Landed parameter (blockIndex u0)

/-- The items are exactly the landed pairs; a landed pair has every block; a pair without its
first block has no block at all. -/
structure PInv (s : State) (P : List Pair) : Prop where
  nodup : P.Nodup
  mem : ∀ p, p ∈ P ↔ LandedIn parameter data s p
  all : ∀ p, LandedIn parameter data s p → ∀ call, s.cache (pblk parameter data p call) ≠ none
  first : ∀ p, s.cache (pblk parameter data p firstCall) = none →
    ∀ call, s.cache (pblk parameter data p call) = none

/-- The local index of a leaf index. -/
def localIdx (i : Index) : Fin (2 ^ subtreeHeight) := ⟨i.val % 2 ^ subtreeHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem localDigestView_fst (digest : MessageDigest) :
    (Lifetime.localDigestView digest).1 = localIdx (digestIndex digest) := rfl

theorem localDigestView_snd (digest : MessageDigest) :
    (Lifetime.localDigestView digest).2 = digestLeaves digest := rfl

/-- The disclosed views account for every revealed FORS coordinate: some disclosed view at its
index selects its leaf in its tree. -/
def DInv (R : List Coordinate) (d : Multiset View) : Prop :=
  ∀ i κ l q, Coordinate.fors i κ l q ∈ R → ∃ v ∈ d, v.1 = localIdx i ∧ v.2 κ = l

/-- The pair was never signed in the log. -/
def Unsigned (L : QueryLog SigningSpec) (p : Pair) : Prop :=
  ∀ entry ∈ L, ∀ sig, entry.2 = some sig → ¬(entry.1 = p.1 ∧ sig.randomness = p.2)

variable (b0 : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))

/-- The excess of the price over the baseline. -/
noncomputable def excess (D : Multiset View) : ℝ≥0∞ := price D - b0

/-- Share of kept views at failing indices. -/
noncomputable def failMass : ℝ≥0∞ :=
  freshAvg Finset.univ fun v : View => if v.1 ∈ Fail then 1 else 0

/-- The cover indicator of a target as a value. -/
noncomputable def witnessFn (v : View) (D : Multiset View) : ℝ≥0∞ := witness v D

end Defs

/-! ### The law of a fresh pair -/

section Mean

theorem landing_le_one : landing ≤ 1 := ForsPrice.landing_le_one

/-- **Mean over a fresh pair.** Only the block of `firstCall` decides landing. -/
theorem pair_mean (parameter : PublicParameter) (F : View → ℝ≥0∞) (C : ℝ≥0∞) :
    ∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
        (if Landed parameter (blockIndex (u firstCall)) then F (viewOf u) else C) =
      landing * freshAvg Finset.univ F + (1 - landing) * C := by
  have hsplit : ∀ u : DigestCall → HashOutput,
      Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
      (if Landed parameter (blockIndex (u firstCall)) then F (viewOf u) else C) =
      Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
        (if Landed parameter (blockIndex (u firstCall)) then F (viewOf u) else 0) +
      C * (Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] *
        (if Landed parameter (blockIndex (u firstCall)) then 0 else 1)) := by
    intro u
    split_ifs <;> ring
  simp only [hsplit, tsum_add, ENNReal.tsum_mul_left]
  rw [fresh_view_mean parameter F, unlanded_mass parameter, mul_comm C]

/-- Expectations distribute over a list sum. -/
theorem tsum_list_sum {β γ : Type} (w : β → ℝ≥0∞) (l : List γ) (f : β → γ → ℝ≥0∞) :
    ∑' x, w x * (l.map (f x)).sum = (l.map fun c => ∑' x, w x * f x c).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, tsum_add, ih]

end Mean

/-! ### Expectation over the blocks of a fresh pair -/

section PairE

/-- Expectation over the fresh blocks of a pair, one per digest call. -/
noncomputable def pairE (F : (DigestCall → HashOutput) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' u, Pr{let z ← ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))}[z = u] * F u

theorem pairE_add (F G : (DigestCall → HashOutput) → ℝ≥0∞) :
    pairE (fun a => F a + G a) = pairE F + pairE G := by
  simp only [pairE, mul_add, tsum_add]

theorem pairE_mono {F G : (DigestCall → HashOutput) → ℝ≥0∞} (h : ∀ a, F a ≤ G a) : pairE F ≤ pairE G :=
  tsum_le_tsum fun a => mul_le_mul_right (h a) _

theorem pairE_const (c : ℝ≥0∞) : pairE (fun _ => c) = c := by
  simp only [pairE, ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one _, one_mul]

theorem pairE_const_mul (c : ℝ≥0∞) (F : (DigestCall → HashOutput) → ℝ≥0∞) :
    pairE (fun a => c * F a) = c * pairE F := by
  simp only [pairE, mul_left_comm _ c, ENNReal.tsum_mul_left]

theorem pairE_list_sum {γ : Type} (l : List γ) (F : (DigestCall → HashOutput) → γ → ℝ≥0∞) :
    pairE (fun a => (l.map (F a)).sum) = (l.map fun c => pairE fun a => F a c).sum := by
  induction l with
  | nil => simpa using pairE_const 0
  | cons c l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [pairE_add, ih]

theorem pairE_eq_sum (F : (DigestCall → HashOutput) → ℝ≥0∞) :
    pairE F = ((Fintype.card HashOutput : ℝ≥0∞) ^ digestCalls)⁻¹ * ∑ u, F u := by
  rw [pairE, tsum_uniform_eq, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

theorem pairE_landed (parameter : PublicParameter) (F : View → ℝ≥0∞) (C : ℝ≥0∞) :
    pairE (fun u => if Landed parameter (blockIndex (u firstCall)) then F (viewOf u) else C) =
      landing * freshAvg Finset.univ F + (1 - landing) * C :=
  pair_mean parameter F C

end PairE

/-! ### A new pair -/

section NewPair

variable (parameter : PublicParameter) (data : PublicData)

/-- Every block of a new pair stored at once. -/
noncomputable def withPair (s : State) (p : Pair) (u : DigestCall → HashOutput) : State :=
  storeAll (pblk parameter data p) u s

/-- The items after a new pair. -/
noncomputable def addPair (P : List Pair) (p : Pair) (u : DigestCall → HashOutput) : List Pair :=
  if Landed parameter (blockIndex (u firstCall)) then p :: P else P

variable {parameter data}

theorem withPair_other (s : State) (p : Pair) (u : DigestCall → HashOutput) (x : HashInput)
    (h0 : ∀ call, x ≠ pblk parameter data p call) :
    (withPair parameter data s p u).cache x = s.cache x :=
  storeAll_cache_other _ u s x fun call heq => h0 call heq.symm

theorem withPair_self (s : State) (p : Pair) (u : DigestCall → HashOutput) (call : DigestCall) :
    (withPair parameter data s p u).cache (pblk parameter data p call) = some (u call) :=
  storeAll_cache_self _ (pblk_call_injective parameter data p) u s call

theorem withPair_known (s : State) (p : Pair) (u : DigestCall → HashOutput) :
    (withPair parameter data s p u).known = s.known ∧
      (withPair parameter data s p u).guesses = s.guesses :=
  storeAll_known _ u s

theorem withPair_other_pair (s : State) (p q : Pair) (hq : q ≠ p) (u : DigestCall → HashOutput)
    (call : DigestCall) :
    (withPair parameter data s p u).cache (pblk parameter data q call) =
      s.cache (pblk parameter data q call) :=
  withPair_other s p u _ fun call' => pblk_ne_of_ne parameter data hq call call'

theorem pview_withPair_self (s : State) (p : Pair) (u : DigestCall → HashOutput) :
    pview parameter data (withPair parameter data s p u) p = viewOf u := by
  simp only [pview, pcache_of_cached parameter data (withPair_self s p u), Option.elim]

theorem pview_withPair_other (s : State) (p q : Pair) (hq : q ≠ p) (u : DigestCall → HashOutput) :
    pview parameter data (withPair parameter data s p u) q = pview parameter data s q := by
  simp only [pview, pcache_congr parameter data (withPair_other_pair s p q hq u)]

theorem not_mem_of_fresh {s : State} {P : List Pair} (hP : PInv parameter data s P) {p : Pair}
    (hp0 : s.cache (pblk parameter data p firstCall) = none) : p ∉ P := by
  intro hp
  obtain ⟨u, hu, _⟩ := (hP.mem p).1 hp
  rw [hp0] at hu
  cases hu

/-- Storing a new pair only grows the state: by `PInv.first` none of its blocks was cached. -/
theorem extends_withPair {s : State} {P : List Pair} (hP : PInv parameter data s P) {p : Pair}
    (hp0 : s.cache (pblk parameter data p firstCall) = none) (u : DigestCall → HashOutput) :
    Extends s (withPair parameter data s p u) := by
  obtain ⟨hk, hg⟩ := withPair_known (parameter := parameter) (data := data) s p u
  refine ⟨fun x v hx => ?_, fun c v hc => by rw [hk]; exact hc, fun g hg' => by rw [hg]; exact hg'⟩
  by_cases hcall : ∃ call, x = pblk parameter data p call
  · obtain ⟨call, rfl⟩ := hcall
    rw [hP.first p hp0 call] at hx
    cases hx
  · push Not at hcall
    rw [withPair_other s p u x hcall]
    exact hx

theorem pinv_withPair {s : State} {P : List Pair} (hP : PInv parameter data s P) {p : Pair}
    (hp0 : s.cache (pblk parameter data p firstCall) = none) (u : DigestCall → HashOutput) :
    PInv parameter data (withPair parameter data s p u) (addPair parameter P p u) := by
  have hpP := not_mem_of_fresh hP hp0
  have hland : ∀ q, q ≠ p → (LandedIn parameter data (withPair parameter data s p u) q ↔
      LandedIn parameter data s q) := by
    intro q hq
    simp only [LandedIn, withPair_other_pair s p q hq]
  refine ⟨?_, fun q => ?_, fun q hq call => ?_, fun q hq call => ?_⟩
  · unfold addPair
    split_ifs
    · exact List.nodup_cons.2 ⟨hpP, hP.nodup⟩
    · exact hP.nodup
  · by_cases hqp : q = p
    · subst hqp
      unfold addPair
      constructor
      · intro hmem
        split_ifs at hmem with hl
        · exact ⟨u firstCall, withPair_self s q u firstCall, hl⟩
        · exact absurd hmem hpP
      · rintro ⟨u0, hu, hl⟩
        rw [withPair_self s q u firstCall] at hu
        cases hu
        rw [ite_eq_left hl]
        exact List.mem_cons_self ..
    · rw [hland q hqp, ← hP.mem q]
      unfold addPair
      split_ifs
      · simp [hqp]
      · rfl
  · by_cases hqp : q = p
    · subst hqp
      rw [withPair_self s q u call]
      exact Option.some_ne_none _
    · rw [withPair_other_pair s p q hqp]
      exact hP.all q ((hland q hqp).1 hq) call
  · by_cases hqp : q = p
    · subst hqp
      rw [withPair_self s q u firstCall] at hq
      cases hq
    · rw [withPair_other_pair s p q hqp] at hq ⊢
      exact hP.first q hq call

end NewPair

/-! ### Properties of the forecast bases -/

section NewPairCore

theorem excess_monoP (b0 : ℝ≥0∞) : Monotone' (excess b0) := excess_mono price_mono b0

theorem excess_ne_top (b0 : ℝ≥0∞) (D : Multiset View) : excess b0 D ≠ ⊤ :=
  ne_top_of_le_ne_top (price_ne_top D) tsub_le_self

theorem witnessFn_mono (v : View) : Monotone' (witnessFn v) := witness_mono v

theorem witnessFn_ne_top (v : View) (D : Multiset View) : witnessFn v D ≠ ⊤ := witness_ne_top v D

end NewPairCore

/-! ### Counting cached randomizers -/

section Count

variable {parameter : PublicParameter} {data : PublicData}

theorem blk_injective' (m : Message) : Function.Injective fun ρ : Randomness => blk parameter data m ρ := by
  intro ρ ρ' h
  by_contra hne
  exact blk_ne_of_ne parameter data m hne h

variable (parameter data) in
/-- Digest inputs of the first call of a message. -/
noncomputable def zeroInputs (m : Message) : Finset HashInput :=
  Finset.univ.image fun ρ => blk parameter data m ρ

theorem cachedCount_eq (m : Message) (s : State) :
    cachedCount parameter data m s = ((zeroInputs parameter data m).filter fun x => s.cache x ≠ none).card := by
  unfold cachedCount zeroInputs
  rw [Finset.filter_image, Finset.card_image_of_injective _ (blk_injective' m)]

/-- A state that differs at one input only has at most one more cached entry of a set. -/
theorem card_filter_le_of_off (T : Finset HashInput) (s s' : State) (x : HashInput)
    (h : ∀ y ∈ T, y ≠ x → s'.cache y = s.cache y) :
    (T.filter fun y => s'.cache y ≠ none).card ≤ (T.filter fun y => s.cache y ≠ none).card + 1 := by
  have hsub : (T.filter fun y => s'.cache y ≠ none) ⊆
      insert x (T.filter fun y => s.cache y ≠ none) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    by_cases hyx : y = x
    · rw [hyx]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hy.1, by rw [← h y hy.1 hyx]; exact hy.2⟩)
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

theorem count_withPair (m : Message) (s : State) (p : Pair) (u : DigestCall → HashOutput) :
    cachedCount parameter data m (withPair parameter data s p u) ≤ cachedCount parameter data m s + 1 := by
  rw [cachedCount_eq, cachedCount_eq]
  refine card_filter_le_of_off _ s _ (pblk parameter data p firstCall) fun y hy hyx => ?_
  obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.1 hy
  refine withPair_other s p u _ fun call heq => hyx ?_
  obtain ⟨-, hcall⟩ := pblk_injective parameter data
    (show pblk parameter data (m, ρ) firstCall = pblk parameter data p call from heq)
  rw [hcall]
  exact heq

end Count

/-! ### The final value and the count invariant -/

section Good

variable (parameter : PublicParameter) (data : PublicData) (Qtot : ℕ) {A : Type}
  (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- The final value: a FORS cover with no decided hit. -/
noncomputable def finalValue (R : List Coordinate) (out : Run HashInput Coordinate HiddenBridge.Outcome × State) :
    ℝ≥0∞ :=
  out.1.1.elim 0 fun outcome =>
    if HiddenBridge.ForsCover parameter data.root outcome (R ++ out.1.2.1) out.2.cache ∧ ¬Realized tg initial out.2
    then 1 else 0

/-- Reveals before a continuation join the reveals the final value reads. -/
theorem finalValue_append {β : Type} (R : List Coordinate) (o1 : Run HashInput Coordinate β × State)
    (o2 : Run HashInput Coordinate HiddenBridge.Outcome × State) :
    finalValue parameter data tg initial R
        ((o2.1.1, o1.1.2.1 ++ o2.1.2.1, o1.1.2.2.1 ++ o2.1.2.2.1, o1.1.2.2.2 ++ o2.1.2.2.2), o2.2) =
      finalValue parameter data tg initial (R ++ o1.1.2.1) o2 := by
  unfold finalValue
  simp only [List.append_assoc]

/-- Cached digest entries of every message, plus the remaining budget, stay bounded. -/
def CountInv (s : State) (budget : ℕ) : Prop :=
  ∀ m : Message, cachedCount parameter data m s + budget ≤ Qtot

end Good

/-! ### One ordinary query -/

section Ordinary

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)

theorem readOutside_cache_ne (x : HashInput) (s : State) :
    ∀ r ∈ support (readOutside x s), ∀ y, y ≠ x → r.2.cache y = s.cache y := by
  intro r hr y hy
  rcases readOutside_support x s r hr with h | ⟨_, h⟩
  · rw [h]
  · rw [h]; exact store_cache_ne s x y hy r.1

/-- An ordinary query changes the cache at most at its input. -/
theorem ordinaryStep_cache_ne (x : HashInput) (s : State) :
    ∀ r ∈ support (ordinaryStep model x s.known s), ∀ y, y ≠ x → r.2.cache y = s.cache y := by
  intro r hr y hy
  unfold ordinaryStep at hr
  split at hr
  · exact readOutside_cache_ne x s r hr y hy
  · split at hr
    · exact readOutside_cache_ne x _ r hr y hy
    · split at hr
      · rw [support_map] at hr
        obtain ⟨r', hr', rfl⟩ := hr
        rw [sampleCoordinate_expose _ s r' hr']
        rfl
      · exact readOutside_cache_ne x s r hr y hy

theorem ordinaryStep_extends (x : HashInput) (s : State) :
    ∀ r ∈ support (ordinaryStep model x s.known s), Extends s r.2 := by
  intro r hr
  exact extends_costStep (H := Empty) model (.inl (.inr (.inl x))) s r (by rw [costStep_ordinary]; exact hr)

variable (parameter : PublicParameter) (data : PublicData)

theorem finalValue_abort (R : List Coordinate) (s : State) :
    finalValue parameter data tg initial R ((none, [], [], []), s) = 0 := rfl

/-- Without a new pair, an ordinary query keeps the items and their views. A query of a later call
of a pair whose first block is cached changes no item: landing reads the first block alone. -/
theorem same_items {x : HashInput} {s s' : State} (hext : Extends s s') (hother : ∀ y, y ≠ x → s'.cache y = s.cache y)
    (hnot : ¬∃ (p : Pair) (call : DigestCall), x = pblk parameter data p call ∧
      s.cache (pblk parameter data p firstCall) = none)
    {P : List Pair} (hP : PInv parameter data s P) :
    PInv parameter data s' P ∧ ∀ q ∈ P, pview parameter data s' q = pview parameter data s q := by
  have hkeep : ∀ y, s.cache y ≠ none → s'.cache y = s.cache y := by
    intro y hy
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hy
    rw [hv]; exact hext.1 y v hv
  have hfirst : ∀ q : Pair, s'.cache (pblk parameter data q firstCall) =
      s.cache (pblk parameter data q firstCall) := by
    intro q
    by_cases hx : x = pblk parameter data q firstCall
    · by_cases hn : s.cache (pblk parameter data q firstCall) = none
      · exact absurd ⟨q, firstCall, hx, hn⟩ hnot
      · exact hkeep _ hn
    · exact hother _ (Ne.symm hx)
  have hland : ∀ q, LandedIn parameter data s' q ↔ LandedIn parameter data s q := by
    intro q; simp only [LandedIn, hfirst q]
  have hcached : ∀ q : Pair, LandedIn parameter data s q → ∀ call,
      s'.cache (pblk parameter data q call) = s.cache (pblk parameter data q call) :=
    fun q hq call => hkeep _ (hP.all q hq call)
  refine ⟨⟨hP.nodup, fun q => (hP.mem q).trans (hland q).symm, fun q hq call => ?_, fun q hq call => ?_⟩,
    fun q hq => ?_⟩
  · rw [hcached q ((hland q).1 hq) call]
    exact hP.all q ((hland q).1 hq) call
  · rw [hfirst q] at hq
    by_cases hxc : x = pblk parameter data q call
    · exact absurd ⟨q, call, hxc, hq⟩ hnot
    · rw [hother _ (Ne.symm hxc)]
      exact hP.first q hq call
  · unfold pview
    rw [pcache_congr parameter data (hcached q ((hP.mem q).1 hq))]

end Ordinary

/-! ### Covers and witnesses -/

/-- A view covered by the reveals is covered by disclosed views accounting for the reveals. -/
theorem witness_pos_of_covered {R : List Coordinate} {d : Multiset View} (hD : DInv R d) (digest : MessageDigest)
    (hcov : Covered (HiddenBridge.revealedSet R) (fullDigestView digest)) :
    1 ≤ witness (Lifetime.localDigestView digest) d := by
  have hall : CoverAll (Lifetime.localDigestView digest) d := by
    intro κ
    have hκ := hcov κ
    unfold TreeCov at hκ
    simp only [fullDigestView, HiddenBridge.revealedSet, Finset.mem_filter, Finset.mem_univ,
      true_and] at hκ
    obtain ⟨v, hv, h1, h2⟩ := hD _ _ _ _ hκ
    exact ⟨v, hv, by rw [localDigestView_fst]; exact h1, by rw [localDigestView_snd]; exact h2⟩
  unfold witness
  rw [ite_eq_left hall]

/-! ### Presampling the other calls of a pair -/

/-! ### What a signing call adds -/

section SignDefs

variable (parameter : PublicParameter) (data : PublicData) (m : Message) (s : State)

/-- Randomizers of the message whose first block is new and lands. -/
noncomputable def newRand (s' : State) : Finset Randomness :=
  Finset.univ.filter fun ρ => s.cache (blk parameter data m ρ) = none ∧ LandedIn parameter data s' (m, ρ)

/-- Pairs created by a signing call. -/
noncomputable def newPairs (s' : State) : List Pair := (newRand parameter data m s s').toList.map fun ρ => (m, ρ)

/-- Disclosure of an existing pair signed by the call. -/
noncomputable def poolDisc (out : Run HashInput Coordinate (Option Signature) × State) : Multiset View :=
  out.1.1.elim 0 fun r => r.elim 0 fun sig =>
    if s.cache (blk parameter data m sig.randomness) = none then 0
    else {pview parameter data out.2 (m, sig.randomness)}

/-- Disclosures after a signing call. -/
noncomputable def discAfter (d : Multiset View) (out : Run HashInput Coordinate (Option Signature) × State) :
    Multiset View :=
  d + ((newPairs parameter data m s out.2).map (pview parameter data out.2) : Multiset View) +
    poolDisc parameter data m s out

theorem newPairs_nodup (s' : State) : (newPairs parameter data m s s').Nodup :=
  (Finset.nodup_toList _).map fun _ _ h => (Prod.ext_iff.1 h).2

theorem mem_newPairs {s' : State} {q : Pair} :
    q ∈ newPairs parameter data m s s' ↔ q.1 = m ∧ s.cache (pblk parameter data q firstCall) = none ∧
      LandedIn parameter data s' q := by
  unfold newPairs newRand
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ρ, ⟨h0, hl⟩, rfl⟩
    exact ⟨rfl, h0, hl⟩
  · rintro ⟨hm, h0, hl⟩
    exact ⟨q.2, ⟨by rw [← hm]; exact h0, by rw [← hm]; exact hl⟩, by rw [← hm]⟩

end SignDefs

/-! ### Cached pairs -/

section SignParams

variable {parameter : PublicParameter} {data : PublicData} {m : Message}

theorem pview_of_pcache {s' : State} {q : Pair} {u : DigestCall → HashOutput}
    (h0 : pcache parameter data q.1 s' q.2 = some u) : pview parameter data s' q = viewOf u := by
  simp only [pview, h0, Option.elim]

end SignParams

/-! ### The three shapes of a completed signing call -/

section SignShape

variable (parameter : PublicParameter) (data : PublicData) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (m : Message) {s : State}

theorem newRand_eq_empty {s' : State} (h : ∀ ρ, RelatedAt parameter data m s s' ρ) :
    newRand parameter data m s s' = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun ρ hρ => ?_
  simp only [newRand, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
  obtain ⟨h0, u, hu, hl⟩ := hρ
  rcases h ρ with he | ⟨_, u', hu', hnl⟩
  · change s'.cache (blk parameter data m ρ) = some u at hu
    rw [he, h0] at hu; cases hu
  · change s'.cache (blk parameter data m ρ) = some u at hu
    rw [hu'] at hu; cases hu; exact hnl hl

theorem newRand_eq_single {s' : State} {ρ : Randomness} (h : ∀ ρ', ρ' ≠ ρ → RelatedAt parameter data m s s' ρ')
    (h0 : s.cache (blk parameter data m ρ) = none) (hl : LandedIn parameter data s' (m, ρ)) :
    newRand parameter data m s s' = {ρ} := by
  ext ρ'
  simp only [newRand, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨h0', u, hu, hl'⟩
    by_contra hne
    rcases h ρ' hne with he | ⟨_, u', hu', hnl⟩
    · change s'.cache (blk parameter data m ρ') = some u at hu
      rw [he, h0'] at hu; cases hu
    · change s'.cache (blk parameter data m ρ') = some u at hu
      rw [hu'] at hu; cases hu; exact hnl hl'
  · rintro rfl
    exact ⟨h0, hl⟩

theorem newRand_eq_empty_of_pool {s' : State} {ρ : Randomness} (h : ∀ ρ', ρ' ≠ ρ → RelatedAt parameter data m s s' ρ')
    (h0 : s.cache (blk parameter data m ρ) ≠ none) : newRand parameter data m s s' = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun ρ' hρ' => ?_
  simp only [newRand, Finset.mem_filter, Finset.mem_univ, true_and] at hρ'
  obtain ⟨h0', u, hu, hl'⟩ := hρ'
  by_cases hne : ρ' = ρ
  · subst hne; exact h0 h0'
  · rcases h ρ' hne with he | ⟨_, u', hu', hnl⟩
    · change s'.cache (blk parameter data m ρ') = some u at hu
      rw [he, h0'] at hu; cases hu
    · change s'.cache (blk parameter data m ρ') = some u at hu
      rw [hu'] at hu; cases hu; exact hnl hl'

/-- **Shapes.** A completed signing call adds nothing, one fresh landed pair, or signs a cached
landed pair. The selected pair has every digest call cached. -/
theorem sign_shape {reveals : List Coordinate} {r : Option Signature} {s' : State}
    (post : SignPost parameter data m Fail s s' reveals r)
    (out : Run HashInput Coordinate (Option Signature) × State) (hout2 : out.2 = s') (hres : out.1.1 = some r) :
    (newRand parameter data m s s' = ∅ ∧ poolDisc parameter data m s out = 0) ∨
    (∃ ρ u, newRand parameter data m s s' = {ρ} ∧ poolDisc parameter data m s out = 0 ∧
      pcache parameter data m s' ρ = some u ∧
      Landed parameter (blockIndex (u firstCall)) ∧
      s.cache (blk parameter data m ρ) = none ∧
      (∀ ρ', ρ' ≠ ρ → RelatedAt parameter data m s s' ρ') ∧
      (r = none → (viewOf u).1 ∈ Fail) ∧ (∀ sig, r = some sig → sig.randomness = ρ)) ∨
    (∃ ρ u sig, newRand parameter data m s s' = ∅ ∧ poolDisc parameter data m s out = {viewOf u} ∧
      r = some sig ∧ sig.randomness = ρ ∧ s.cache (blk parameter data m ρ) = some (u firstCall) ∧
      pcache parameter data m s' ρ = some u) := by
  subst hout2
  rcases post with ⟨hrn, _, hrel⟩ | ⟨ρ, u, ⟨hs0, hl, hs0r, hothers⟩, _, hsig, hfl⟩
  · left
    refine ⟨newRand_eq_empty parameter data m hrel, ?_⟩
    unfold poolDisc; rw [hres, hrn]; rfl
  · rcases hs0r with hn | he
    · right; left
      refine ⟨ρ, u, newRand_eq_single parameter data m hothers hn
          ⟨u firstCall, cached_of_pcache (p := (m, ρ)) parameter data hs0 firstCall, hl⟩, ?_,
        hs0, hl, hn, hothers, fun hrn => (hfl hrn).2 hn, hsig⟩
      unfold poolDisc
      rw [hres]
      rcases r with _ | sig
      · rfl
      · simp only [Option.elim]
        rw [hsig sig rfl, ite_eq_left hn]
    · rcases r with _ | sig
      · left
        refine ⟨newRand_eq_empty_of_pool parameter data m hothers (by rw [he]; exact Option.some_ne_none _), ?_⟩
        unfold poolDisc; rw [hres]; rfl
      · right; right
        refine ⟨ρ, u, sig, newRand_eq_empty_of_pool parameter data m hothers
          (by rw [he]; exact Option.some_ne_none _), ?_, rfl, hsig sig rfl, he, hs0⟩
        unfold poolDisc
        rw [hres]
        simp only [Option.elim]
        rw [hsig sig rfl, ite_eq_right (by rw [he]; exact Option.some_ne_none _)]
        congr 1
        exact pview_of_pcache (q := (m, ρ)) hs0

end SignShape

/-! ### Signing helpers -/

theorem unsigned_of_append {L : QueryLog SigningSpec} {e : (_ : Message) × Option Signature} {q : Pair}
    (h : Unsigned (L ++ [e]) q) : Unsigned L q :=
  fun entry he sig hs => h entry (List.mem_append_left _ he) sig hs

theorem not_unsigned_signed {m : Message} {L : QueryLog SigningSpec} {sig : Signature} :
    ¬Unsigned (L ++ [⟨m, some sig⟩]) (m, sig.randomness) := fun h =>
  h ⟨m, some sig⟩ (List.mem_append_right _ (List.mem_singleton_self _)) sig rfl ⟨rfl, rfl⟩

end FORS.Security.ForsPotential
end

end

-- FORS/CoverPotential/Game.lean
section

@[expose] public section

/-! The rest of the game of an arbitrary adaptive adversary as a cost program (`advProg`): every
adversary step is a draw, an ordinary hash query or a signing call, and verification is a lifted
hash computation (`finishGame`). -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner FORS.Base.Domination

attribute [local instance] Classical.propDecidable

section Program

variable (parameter : PublicParameter) (data : PublicData)

/-- Verification of the forgery, with the log so far. -/
noncomputable def finishGame (L : QueryLog SigningSpec) (forgery : Forgery) : OracleComp CostSpec HiddenBridge.Outcome := do
  let verified ← liftM (Concrete.verify (⟨data.root, parameter⟩ : PublicKey) forgery.message forgery.signature :
    OracleComp HashSpec Bool)
  return (forgery, L, verified)

/-- The rest of the game from an adversary computation and a log prefix. -/
noncomputable def advProg (M : OracleComp (OracleWorld + SigningSpec) Forgery) (L : QueryLog SigningSpec) :
    OracleComp CostSpec HiddenBridge.Outcome :=
  (simulateQ (costInteraction parameter data) M).run >>= fun r => finishGame parameter data (L ++ r.2) r.1

theorem costRestX_eq (adversary : Adversary) :
    HiddenBridge.costRestX parameter data adversary =
      advProg parameter data (adversary.main ⟨data.root, parameter⟩) [] := by
  unfold HiddenBridge.costRestX advProg finishGame
  refine bind_congr fun r => ?_
  rcases r with ⟨forgery, log⟩
  simp only [List.nil_append]

theorem advProg_pure (forgery : Forgery) (L : QueryLog SigningSpec) :
    advProg parameter data (pure forgery) L = finishGame parameter data L forgery := by
  unfold advProg
  rw [simulateQ_pure, WriterT.run_pure, pure_bind]
  simp

theorem advProg_draw (draw : ℕ) (next : Fin (draw + 1) → OracleComp (OracleWorld + SigningSpec) Forgery)
    (L : QueryLog SigningSpec) :
    advProg parameter data (liftM ((OracleWorld + SigningSpec).query (.inl (.inl draw))) >>= next) L =
      liftM (CostSpec.query (.inl (.inl draw))) >>= fun v => advProg parameter data (next v) L := by
  unfold advProg
  rw [simulateQ_bind, WriterT.run_bind, simulateQ_spec_query]
  change (((fun v => (v, (∅ : QueryLog SigningSpec))) <$> (liftM (CostSpec.query (.inl (.inl draw))) :
      OracleComp CostSpec _)) >>= _) >>= _ = _
  simp only [bind_map_left, bind_assoc]
  rfl

theorem advProg_hash (bytes : HashInput) (next : HashOutput → OracleComp (OracleWorld + SigningSpec) Forgery)
    (L : QueryLog SigningSpec) :
    advProg parameter data (liftM ((OracleWorld + SigningSpec).query (.inl (.inr bytes))) >>= next) L =
      liftM (CostSpec.query (.inl (.inr (.inl bytes)))) >>= fun v => advProg parameter data (next v) L := by
  unfold advProg
  rw [simulateQ_bind, WriterT.run_bind, simulateQ_spec_query]
  change (((fun v => (v, (∅ : QueryLog SigningSpec))) <$> (liftM (CostSpec.query (.inl (.inr (.inl bytes)))) :
      OracleComp CostSpec _)) >>= _) >>= _ = _
  simp only [bind_map_left, bind_assoc]
  rfl

theorem advProg_sign (message : Message) (next : Option Signature → OracleComp (OracleWorld + SigningSpec) Forgery)
    (L : QueryLog SigningSpec) :
    advProg parameter data (liftM ((OracleWorld + SigningSpec).query (.inr message)) >>= next) L =
      signCostSource parameter data message >>= fun r => advProg parameter data (next r) (L ++ [⟨message, r⟩]) := by
  unfold advProg
  rw [simulateQ_bind, WriterT.run_bind, simulateQ_spec_query]
  change ((QueryImpl.withLogging (spec := SigningSpec) (m := OracleComp CostSpec)
      (fun message => GraphView.signCostSource parameter data message) message).run >>= _) >>= _ = _
  rw [QueryImpl.run_withLogging_apply]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun r => ?_
  rw [bind_map_left]
  refine bind_congr fun r' => ?_
  simp only [List.append_assoc]

end Program

end FORS.Security.ForsPotential
end

end

-- FORS/CoverPotential/Groups.lean
section

@[expose] public section

/-! The groups of the unsigned messages in the virtual future of the scan signer. Every message with
cached digests acts on a base function by its group operator (`LoopWalk.grp`, over the randomizers
of the message, the statuses read from the cache); the virtual future of a term is the groups of the
live messages applied to the one-coin virtual future of the future pairs. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.ForsPotential

variable [Params]

open FORS.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner
  FORS.Base.Domination Common.LoopWalk FORS.LoopWalk

attribute [local instance] Classical.propDecidable

instance : Nonempty Randomness := ⟨0⟩

section Defs

variable (parameter : PublicParameter) (data : PublicData)

/-- What a cached landed pair discloses when it is signed: its view, or nothing for an excluded
pair (a candidate does not count its own signature). -/
noncomputable def extOf (s : State) (excl : Pair → Prop) (m : Message) (ρ : Randomness) : Multiset View :=
  if excl (m, ρ) then 0 else {pview parameter data s (m, ρ)}

/-- **The group of a message.** -/
noncomputable def grpM (s : State) (excl : Pair → Prop) (m : Message) (F : Multiset View → ℝ≥0∞)
    (d : Multiset View) : ℝ≥0∞ :=
  grp (nextRand (data.steps m)) landing digestAttemptLimit Finset.univ (stOf parameter data m s) (extOf parameter data s excl m) F d

/-- The groups of a list of messages. -/
noncomputable def grpAll (s : State) (excl : Pair → Prop) : List Message → (Multiset View → ℝ≥0∞) →
    Multiset View → ℝ≥0∞
  | [], F => F
  | m :: Ms, F => grpM parameter data s excl m (grpAll s excl Ms F)

/-- The mass that the group of a message leaves on the identity. -/
noncomputable def idMassM (s : State) (m : Message) : ℝ≥0∞ :=
  idMass (nextRand (data.steps m)) landing digestAttemptLimit (stOf parameter data m s)

end Defs

section Basic

variable {parameter : PublicParameter} {data : PublicData}

/-- A randomizer whose status is a hit is a landed pair. -/
theorem landedIn_of_stOf_hit {s : State} {m : Message} {ρ : Randomness}
    (h : stOf parameter data m s ρ = .hit) : LandedIn parameter data s (m, ρ) := by
  unfold stOf at h
  cases hc : s.cache (blk parameter data m ρ) with
  | none => rw [hc] at h; cases h
  | some u0 =>
      rw [hc] at h
      simp only [Option.elim] at h
      by_cases hl : Landed parameter (blockIndex u0)
      · exact ⟨u0, hc, hl⟩
      · rw [ite_eq_right hl] at h; cases h

/-- The pair invariant of the scan is the state part of `PInv`. -/
theorem pairInv_of_pinv {s : State} {P : List Pair} (hP : PInv parameter data s P) (m : Message) :
    PairInv parameter data m s := fun ρ =>
  ⟨fun h call => hP.first (m, ρ) h call,
    fun u0 h hl call => Option.ne_none_iff_isSome.1 (hP.all (m, ρ) ⟨u0, h, hl⟩ call)⟩

theorem grpAll_le_of_le (s : State) (excl : Pair → Prop) {F G : Multiset View → ℝ≥0∞} (h : ∀ e, F e ≤ G e) :
    ∀ (Ms : List Message) (d : Multiset View), grpAll parameter data s excl Ms F d ≤ grpAll parameter data s excl Ms G d
  | [], d => h d
  | _ :: Ms, d => grp_le_of_le _ _ (grpAll_le_of_le s excl h Ms) d

theorem grpAll_congr (s : State) (excl : Pair → Prop) {F G : Multiset View → ℝ≥0∞} (h : ∀ e, F e = G e)
    (Ms : List Message) (d : Multiset View) : grpAll parameter data s excl Ms F d = grpAll parameter data s excl Ms G d :=
  le_antisymm (grpAll_le_of_le s excl (fun e => (h e).le) Ms d) (grpAll_le_of_le s excl (fun e => (h e).ge) Ms d)

theorem grpAll_add (s : State) (excl : Pair → Prop) (F G : Multiset View → ℝ≥0∞) :
    ∀ (Ms : List Message) (d : Multiset View), grpAll parameter data s excl Ms (fun e => F e + G e) d =
      grpAll parameter data s excl Ms F d + grpAll parameter data s excl Ms G d
  | [], _ => rfl
  | m :: Ms, d => by
      simp only [grpAll, grpM]
      rw [grp_congr _ _ (fun e => grpAll_add s excl F G Ms e), grp_add]

theorem grpAll_const_mul (s : State) (excl : Pair → Prop) (c : ℝ≥0∞) (F : Multiset View → ℝ≥0∞) :
    ∀ (Ms : List Message) (d : Multiset View), grpAll parameter data s excl Ms (fun e => c * F e) d =
      c * grpAll parameter data s excl Ms F d
  | [], _ => rfl
  | m :: Ms, d => by
      simp only [grpAll, grpM]
      rw [grp_congr _ _ (fun e => grpAll_const_mul s excl c F Ms e), grp_const_mul]

theorem grpAll_const (s : State) (excl : Pair → Prop) (c : ℝ≥0∞) :
    ∀ (Ms : List Message) (d : Multiset View), grpAll parameter data s excl Ms (fun _ => c) d = c
  | [], _ => rfl
  | m :: Ms, d => by
      simp only [grpAll, grpM]
      rw [grp_congr _ _ (fun e => grpAll_const s excl c Ms e), grp_const landing_le_one Finset.univ_nonempty]

theorem grpAll_shift (s : State) (excl : Pair → Prop) (F : Multiset View → ℝ≥0∞) (x : Multiset View) :
    ∀ (Ms : List Message) (d : Multiset View), grpAll parameter data s excl Ms (fun e => F (e + x)) d =
      grpAll parameter data s excl Ms F (d + x)
  | [], _ => rfl
  | m :: Ms, d => by
      simp only [grpAll, grpM]
      rw [grp_congr _ _ (fun e => grpAll_shift s excl F x Ms e), grp_shift]

theorem grpAll_freshAvg {W : Type} [DecidableEq W] (T : Finset W) (s : State) (excl : Pair → Prop)
    (h : W → Multiset View → ℝ≥0∞) :
    ∀ (Ms : List Message) (d : Multiset View),
      grpAll parameter data s excl Ms (fun e => freshAvg T fun t => h t e) d =
        freshAvg T (fun t => grpAll parameter data s excl Ms (h t) d)
  | [], _ => rfl
  | m :: Ms, d => by
      simp only [grpAll, grpM]
      rw [grp_congr _ _ (fun e => grpAll_freshAvg T s excl h Ms e), grp_freshAvg]

theorem grpAll_mono (s : State) (excl : Pair → Prop) {F : Multiset View → ℝ≥0∞} (hF : Monotone' F) :
    ∀ Ms : List Message, Monotone' (grpAll parameter data s excl Ms F)
  | [] => hF
  | _ :: Ms => grp_mono _ _ (grpAll_mono s excl hF Ms)

theorem grpAll_ne_top (s : State) (excl : Pair → Prop) {F : Multiset View → ℝ≥0∞} (hF : ∀ e, F e ≠ ⊤) :
    ∀ (Ms : List Message) (d : Multiset View), grpAll parameter data s excl Ms F d ≠ ⊤
  | [], d => hF d
  | _ :: Ms, d => grp_ne_top landing_le_one Finset.univ_nonempty _ _ (grpAll_ne_top s excl hF Ms) d

theorem le_grpAll (s : State) (excl : Pair → Prop) {F : Multiset View → ℝ≥0∞} (hF : Monotone' F) :
    ∀ (Ms : List Message) (d : Multiset View), F d ≤ grpAll parameter data s excl Ms F d
  | [], _ => le_rfl
  | _ :: Ms, d => le_trans (le_grpAll s excl hF Ms d)
      (le_grp landing_le_one Finset.univ_nonempty _ _ (grpAll_mono s excl hF Ms) d)

/-- The groups do not depend on the order of the messages. -/
theorem grpAll_perm (s : State) (excl : Pair → Prop) (F : Multiset View → ℝ≥0∞) {Ms Ms' : List Message}
    (h : Ms.Perm Ms') : ∀ d, grpAll parameter data s excl Ms F d = grpAll parameter data s excl Ms' F d := by
  induction h with
  | nil => intro d; rfl
  | cons m _ ih =>
      intro d
      simp only [grpAll, grpM]
      exact grp_congr _ _ ih d
  | swap a b l =>
      intro d
      exact grp_comm _ digestAttemptLimit _ _ _ _ _ d
  | trans _ _ ih1 ih2 => intro d; rw [ih1, ih2]

/-- A message without cached digest has the identity as its group. -/
theorem grpM_untouched (s : State) (excl : Pair → Prop) (m : Message)
    (h : ∀ ρ, s.cache (blk parameter data m ρ) = none) (F : Multiset View → ℝ≥0∞) (d : Multiset View) :
    grpM parameter data s excl m F d = F d := by
  unfold grpM
  refine grp_fresh landing_le_one _ (fun ρ => ?_) _ F d
  simp [stOf, h ρ]

end Basic

/-! ### One digest query on a new pair -/

section Probe

variable {parameter : PublicParameter} {data : PublicData}

theorem stOf_withPair_self (s : State) (p : Pair) (u : DigestCall → HashOutput) :
    stOf parameter data p.1 (withPair parameter data s p u) =
      Function.update (stOf parameter data p.1 s) p.2 (if Landed parameter (blockIndex (u firstCall)) then .hit else .miss) := by
  funext ρ
  by_cases hρ : ρ = p.2
  · subst hρ
    rw [Function.update_self]
    have h : (withPair parameter data s p u).cache (blk parameter data p.1 p.2) = some (u firstCall) := withPair_self s p u firstCall
    simp only [stOf, h, Option.elim]
  · rw [Function.update_of_ne hρ]
    have hne : (p.1, ρ) ≠ p := fun h => hρ (congrArg Prod.snd h)
    have h : (withPair parameter data s p u).cache (blk parameter data p.1 ρ) = s.cache (blk parameter data p.1 ρ) :=
      withPair_other_pair s p (p.1, ρ) hne u firstCall
    simp only [stOf, h]

theorem stOf_withPair_other (s : State) (p : Pair) (u : DigestCall → HashOutput) {m : Message} (hm : m ≠ p.1) :
    stOf parameter data m (withPair parameter data s p u) = stOf parameter data m s := by
  funext ρ
  have hne : (m, ρ) ≠ p := fun h => hm (congrArg Prod.fst h)
  have h : (withPair parameter data s p u).cache (blk parameter data m ρ) = s.cache (blk parameter data m ρ) :=
    withPair_other_pair s p (m, ρ) hne u firstCall
  simp only [stOf, h]

theorem extOf_withPair_other (s : State) (p : Pair) (u : DigestCall → HashOutput) (excl : Pair → Prop) {m : Message} {ρ : Randomness}
    (hne : (m, ρ) ≠ p) :
    extOf parameter data (withPair parameter data s p u) excl m ρ = extOf parameter data s excl m ρ := by
  unfold extOf
  rw [pview_withPair_other s p (m, ρ) hne u]

theorem grpM_withPair_other (s : State) (p : Pair) (u : DigestCall → HashOutput) (excl : Pair → Prop) {m : Message}
    (hm : m ≠ p.1) (F : Multiset View → ℝ≥0∞) (d : Multiset View) :
    grpM parameter data (withPair parameter data s p u) excl m F d = grpM parameter data s excl m F d := by
  unfold grpM
  rw [stOf_withPair_other s p u hm]
  exact grp_congr_ext _ (fun ρ _ => extOf_withPair_other s p u excl fun h => hm (congrArg Prod.fst h)) F d

theorem grpAll_withPair_other (s : State) (p : Pair) (u : DigestCall → HashOutput) (excl : Pair → Prop)
    (F : Multiset View → ℝ≥0∞) :
    ∀ (Ms : List Message), p.1 ∉ Ms → ∀ d,
      grpAll parameter data (withPair parameter data s p u) excl Ms F d = grpAll parameter data s excl Ms F d
  | [], _, _ => rfl
  | m :: Ms, hm, d => by
      have hm1 : m ≠ p.1 := fun h => hm (h ▸ List.mem_cons_self ..)
      have hm2 : p.1 ∉ Ms := fun h => hm (List.mem_cons_of_mem _ h)
      simp only [grpAll]
      rw [grpM_withPair_other s p u excl hm1]
      exact grp_congr _ _ (fun e => grpAll_withPair_other s p u excl F Ms hm2 e) d

theorem grpM_withPair_self (s : State) (p : Pair) (u : DigestCall → HashOutput) (excl : Pair → Prop)
    (F : Multiset View → ℝ≥0∞) (d : Multiset View) :
    grpM parameter data (withPair parameter data s p u) excl p.1 F d =
      grp (nextRand (data.steps p.1)) landing digestAttemptLimit Finset.univ
        (Function.update (stOf parameter data p.1 s) p.2 (if Landed parameter (blockIndex (u firstCall)) then .hit else .miss))
        (Function.update (extOf parameter data s excl p.1) p.2 (if excl p then 0 else {viewOf u})) F d := by
  unfold grpM
  rw [stOf_withPair_self]
  congr 1
  funext ρ
  by_cases hρ : ρ = p.2
  · subst hρ
    rw [Function.update_self]
    unfold extOf
    rw [show ((p.1, p.2) : Pair) = p from rfl, pview_withPair_self]
  · rw [Function.update_of_ne hρ]
    exact extOf_withPair_other s p u excl fun h => hρ (congrArg Prod.snd h)

/-- One more future pair in front of the future. -/
theorem creations_one {U : Finset View} {land : ℝ≥0∞} (G : List View → ℝ≥0∞) :
    ∀ k J, creations U land (fun I => (1 - land) * G I + land * freshAvg U fun v => G (v :: I)) k J =
      creations U land G (k + 1) J
  | 0, _ => rfl
  | k + 1, J => by
      have h : (fun v => creations U land (fun I => (1 - land) * G I + land * freshAvg U fun v => G (v :: I)) k (v :: J)) =
          fun v => creations U land G (k + 1) (v :: J) := funext fun v => creations_one G k (v :: J)
      rw [creations, creations_one G k J, h]
      rfl

/-- **One digest query, one term.** The block of a new pair of a listed message is read: in the mean
the groups applied to the virtual future are paid by one more future pair, provided the coin `w`
pays `(2 − landing)/2^128` through the mass that the group of the message leaves on the identity. -/
theorem grpAll_probe {w : ℝ≥0∞} (hw : w ≤ 1) {f : Multiset View → ℝ≥0∞} (hf : Monotone' f) (hfin : ∀ D, f D ≠ ⊤)
    (s : State) (p : Pair) (hp0 : s.cache (pblk parameter data p firstCall) = none) (excl : Pair → Prop)
    (Ms : List Message) (hMs : Ms.Nodup) (hp : p.1 ∈ Ms)
    (hrate : (Fintype.card Randomness : ℝ≥0∞)⁻¹ * ((1 - landing) + 1) ≤ landing * w * idMassM parameter data s p.1)
    (n : ℕ) (I : List View) (d : Multiset View) :
    pairE (fun u => grpAll parameter data (withPair parameter data s p u) excl Ms
        (virtualOnce Finset.univ w f n I) d) ≤
      (1 - landing) * grpAll parameter data s excl Ms (virtualOnce Finset.univ w f n I) d +
        landing * freshAvg Finset.univ (fun v => grpAll parameter data s excl Ms
          (virtualOnce Finset.univ w f n (v :: I)) d) := by
  set Ms' := Ms.erase p.1 with hMs'
  have hperm : Ms.Perm (p.1 :: Ms') := List.perm_cons_erase hp
  have hnot : p.1 ∉ Ms' := fun h => (List.Nodup.mem_erase_iff hMs).1 h |>.1 rfl
  set X : Multiset View → ℝ≥0∞ := grpAll parameter data s excl Ms' (virtualOnce Finset.univ w f n I) with hX
  have hXmono : Monotone' X := grpAll_mono s excl (virtualOnce_mono hf n I) Ms'
  have hXfin : ∀ e, X e ≠ ⊤ :=
    grpAll_ne_top s excl (virtualOnce_ne_top Finset.univ_nonempty hw hfin n I) Ms'
  have hst : stOf parameter data p.1 s p.2 = .fresh := by
    have h : s.cache (blk parameter data p.1 p.2) = none := hp0
    simp [stOf, h]
  -- the left-hand side through the group of the message
  set Fh : View → ℝ≥0∞ := fun v => grp (nextRand (data.steps p.1)) landing digestAttemptLimit Finset.univ
    (Function.update (stOf parameter data p.1 s) p.2 .hit)
    (Function.update (extOf parameter data s excl p.1) p.2 (if excl p then 0 else {v})) X d with hFh
  set Cm : ℝ≥0∞ := grp (nextRand (data.steps p.1)) landing digestAttemptLimit Finset.univ
    (Function.update (stOf parameter data p.1 s) p.2 .miss) (extOf parameter data s excl p.1) X d with hCm
  have hleft : ∀ u, grpAll parameter data (withPair parameter data s p u) excl Ms
      (virtualOnce Finset.univ w f n I) d =
      if Landed parameter (blockIndex (u firstCall)) then Fh (viewOf u) else Cm := by
    intro u
    rw [grpAll_perm _ excl _ hperm d]
    simp only [grpAll]
    rw [grpM_withPair_self,
      grp_congr _ _ (fun e => grpAll_withPair_other s p u excl (virtualOnce Finset.univ w f n I) Ms' hnot e) d]
    by_cases hl : Landed parameter (blockIndex (u firstCall))
    · simp only [hl, ite_true]
      rfl
    · simp only [hl, ite_false]
      exact grp_congr_ext _ (fun ρ hρ => by
        by_cases h : ρ = p.2
        · subst h; rw [Function.update_self] at hρ; cases hρ
        · rw [Function.update_of_ne h]) X d
  rw [show (fun u => grpAll parameter data (withPair parameter data s p u) excl Ms
      (virtualOnce Finset.univ w f n I) d) = fun u => if Landed parameter (blockIndex (u firstCall)) then Fh (viewOf u) else Cm
      from funext hleft, pairE_landed parameter Fh Cm]
  have hstep := probe_step (σ := (nextRand (data.steps p.1))) (p := landing) (A := digestAttemptLimit) (U := (Finset.univ : Finset View))
    landing_le_one Finset.univ_nonempty (stOf parameter data p.1 s) (extOf parameter data s excl p.1) hXmono hXfin d
    p.2 hst (fun j h0 hj => nextRand_pow_ne (data.steps p.1) p.2 j h0 (lt_trans hj (by unfold digestAttemptLimit; norm_num))) w hw
    (fun v => if excl p then 0 else {v}) (fun v => by split_ifs <;> simp) hrate
  refine le_trans hstep (le_of_eq ?_)
  -- the right-hand side through the group of the message
  have hcoin : ∀ (v : View) (e : Multiset View), virtualOnce Finset.univ w f n (v :: I) e =
      w * virtualOnce Finset.univ w f n I (e + {v}) + (1 - w) * virtualOnce Finset.univ w f n I e := fun _ _ => rfl
  have hXv : ∀ (v : View) (e : Multiset View), grpAll parameter data s excl Ms' (virtualOnce Finset.univ w f n (v :: I)) e =
      w * X (e + {v}) + (1 - w) * X e := by
    intro v e
    rw [grpAll_congr s excl (hcoin v) Ms' e,
      grpAll_add s excl (fun e => w * virtualOnce Finset.univ w f n I (e + {v})), grpAll_const_mul, grpAll_const_mul,
      grpAll_shift]
  have hR1 : grpAll parameter data s excl Ms (virtualOnce Finset.univ w f n I) d = grpM parameter data s excl p.1 X d := by
    rw [grpAll_perm _ excl _ hperm d]; rfl
  have hR2 : ∀ v, grpAll parameter data s excl Ms (virtualOnce Finset.univ w f n (v :: I)) d =
      grpM parameter data s excl p.1 (fun e => w * X (e + {v}) + (1 - w) * X e) d := by
    intro v
    rw [grpAll_perm _ excl _ hperm d]
    simp only [grpAll]
    exact grp_congr _ _ (hXv v) d
  rw [hR1, show (fun v => grpAll parameter data s excl Ms (virtualOnce Finset.univ w f n (v :: I)) d) = _ from funext hR2]
  unfold grpM
  rw [grp_add _ _ (fun e => (1 - landing) * X e), grp_const_mul, grp_const_mul, grp_freshAvg]

end Probe

/-! ### One signing call -/

section SignScan

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) (m : Message)

/-- **The scan from a start, with the fresh pair it completes.** A trial reads the index block
alone; the rest of the pair follows in the final assembly, so the weight reads the state only
through `pcache` and can only grow under a fresh store. -/
theorem scan_bound_comb
    (hparse : ∀ ρ call, model.parse (GraphView.pblk parameter data m ρ call) = none)
    (hkind : ∀ ρ call, tg.kind (GraphView.pblk parameter data m ρ call) = .none)
    (s : State) (hinv : PairInv parameter data m s)
    (gf : View → ℝ≥0∞) (gp : Randomness → View → ℝ≥0∞) (attempts : ℕ) (hA : attempts ≤ 2 ^ 128)
    (budget : ℕ) (start : Randomness) :
    ∑' out, Pr{let x ← interp tg initial model (signCostSourceLoop parameter data m (data.step m) attempts start) budget s}[x = out] *
        (freshNewWeight parameter data m s gf out + outWeight parameter data m s 0 gp out) ≤
      walk (nextRand (data.steps m)) landing (stOf parameter data m s) (poolValue parameter data m s gp)
        (freshAvg Finset.univ gf) 0 attempts start := by
  refine scan_boundW tg initial model parameter data m hparse hkind s gf gp
    (fun r s' => freshNewWeight parameter data m s gf ((r, [], [], []), s') +
      outWeight parameter data m s 0 gp ((r, [], [], []), s'))
    (fun _ => by simp [freshNewWeight, outWeight]) ?_ ?_ ?_ attempts hA budget s start
    (fun _ => Or.inl rfl) hinv (fun _ _ _ => rfl)
  · -- a fresh store only grows the weight
    intro r s' y v hy
    refine add_le_add ?_ ?_
    · unfold freshNewWeight
      simp only
      split_ifs with hr
      · refine Finset.sum_le_sum fun ρ _ => ?_
        split_ifs
        · exact pcache_elim_store_mono parameter data m ρ s' y v hy _
        · exact le_rfl
      · exact le_rfl
    · unfold outWeight
      simp only
      rcases r with _ | (_ | sig)
      · exact le_rfl
      · exact le_rfl
      · exact pcache_elim_store_mono parameter data m sig.randomness s' y v hy _
  · -- an exhausted scan weighs nothing
    intro s' hrel
    simp only [freshNewWeight, outWeight, Option.isSome_some, ite_true, add_zero]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    split_ifs with hn
    · cases hpc : pcache parameter data m s' ρ with
      | none => rfl
      | some w =>
          have h0 := first_of_pcache parameter data hpc
          rcases hrel ρ with h | ⟨_, u1, hu', hnl⟩
          · rw [h, hn] at h0; cases h0
          · rw [hu'] at h0
            cases h0
            simp only [Option.elim, ite_eq_right hnl]
    · rfl
  · -- the final assembly weighs its own pair
    intro ρ s' u b hoff hs0 out hout
    have hext := interp_extends tg initial model _ b s' out hout
    have hpcρ : pcache parameter data m out.2 ρ = some u :=
      pcache_of_cached (p := (m, ρ)) parameter data fun call => hext.1 _ _ (hs0 call)
    have hkeep := finish_keeps_msg tg initial model parameter data m ρ b s' out hout
    have hother : ∀ ρ', ρ' ≠ ρ → pcache parameter data m out.2 ρ' = pcache parameter data m s' ρ' := by
      intro ρ' hne
      exact pcache_congr (p := (m, ρ')) parameter data fun call =>
        hkeep _ (msgInput_digestInput parameter data.root m ρ' call) fun call' =>
          GraphView.pblk_ne_of_ne parameter data m hne call call'
    show freshNewWeight parameter data m s gf ((out.1.1, [], [], []), out.2) +
      outWeight parameter data m s 0 gp ((out.1.1, [], [], []), out.2) ≤ _
    by_cases hsome : out.1.1.isSome
    · rw [ite_eq_left hsome, hpcρ]
      simp only [Option.elim]
      have hfresh : freshNewWeight parameter data m s gf ((out.1.1, [], [], []), out.2) =
          if s.cache (blk parameter data m ρ) = none then
            (if Landed parameter (blockIndex (u firstCall)) then gf (viewOf u) else 0) else 0 := by
        simp only [freshNewWeight, ite_eq_left hsome]
        rw [Finset.sum_eq_single ρ]
        · simp only [hpcρ, Option.elim]
        · intro ρ' _ hne
          split_ifs with hn
          · rw [hother ρ' hne]
            cases hpc : pcache parameter data m s' ρ' with
            | none => rfl
            | some w =>
                have h0 := first_of_pcache parameter data hpc
                rcases hoff ρ' hne with h | ⟨_, u1, hu', hnl⟩
                · rw [h, hn] at h0; cases h0
                · rw [hu'] at h0
                  cases h0
                  simp only [Option.elim, ite_eq_right hnl]
          · rfl
        · intro h; exact absurd (Finset.mem_univ ρ) h
      have hpool : outWeight parameter data m s 0 gp ((out.1.1, [], [], []), out.2) ≤
          if s.cache (blk parameter data m ρ) = none then 0 else gp ρ (viewOf u) := by
        have h := outWeight_finish_le tg initial model parameter data m s 0 gp ρ b s' out hout
        rw [ite_eq_left hsome, hpcρ] at h
        simp only [Option.elim, pairWeight] at h
        refine le_trans h (le_of_eq ?_)
        split_ifs <;> simp
      refine le_trans (add_le_add (le_of_eq hfresh) hpool) (le_of_eq ?_)
      simp only [pairWeight]
      split_ifs <;> simp [-SampleableType.prEvent_uniformSample]
    · rw [ite_eq_right hsome]
      simp only [freshNewWeight, ite_eq_right hsome, zero_add]
      unfold outWeight
      cases hr : out.1.1 with
      | none => rfl
      | some r => simp [hr] at hsome

variable {parameter data m}

/-- **Pointwise upper value of a signing outcome** for a monotone function of the disclosures. -/
theorem upper_pointX {X : Multiset View → ℝ≥0∞} (hX : Monotone' X) {s : State} (d : Multiset View)
    (excl : Pair → Prop) (out : Run HashInput Coordinate (Option Signature) × State)
    (r : Option Signature) (hres : out.1.1 = some r) (Fail : Finset (Fin (2 ^ subtreeHeight)))
    (shape : (newRand parameter data m s out.2 = ∅ ∧ poolDisc parameter data m s out = 0) ∨
      (∃ ρ u, newRand parameter data m s out.2 = {ρ} ∧ poolDisc parameter data m s out = 0 ∧
        pcache parameter data m out.2 ρ = some u ∧ Landed parameter (blockIndex (u firstCall)) ∧
        s.cache (blk parameter data m ρ) = none ∧
        (∀ ρ', ρ' ≠ ρ → RelatedAt parameter data m s out.2 ρ') ∧
        (r = none → (viewOf u).1 ∈ Fail) ∧ (∀ sig, r = some sig → sig.randomness = ρ)) ∨
      (∃ ρ u sig, newRand parameter data m s out.2 = ∅ ∧ poolDisc parameter data m s out = {viewOf u} ∧
        r = some sig ∧ sig.randomness = ρ ∧ s.cache (blk parameter data m ρ) = some (u firstCall) ∧
        pcache parameter data m out.2 ρ = some u))
    (hex : ∀ sig, r = some sig → s.cache (blk parameter data m sig.randomness) ≠ none → ¬excl (m, sig.randomness)) :
    X (discAfter parameter data m s d out) ≤
      X d + (freshNewWeight parameter data m s (fun v => X (d + {v}) - X d) out +
        outWeight parameter data m s 0 (fun ρ v => if excl (m, ρ) then 0 else X (d + {v}) - X d) out) := by
  unfold discAfter newPairs
  rcases shape with ⟨hnew, hpool⟩ | ⟨ρ, u, hnew, hpool, h0, hl, hs0, hothers, _, _⟩ |
      ⟨ρ, u, sig, hnew, hpool, hr, hsig, hs0, h0⟩
  · rw [hnew, hpool]
    simp only [Finset.toList_empty, List.map_nil, Multiset.coe_nil, add_zero]
    exact le_self_add
  · rw [hnew, hpool, Finset.toList_singleton]
    have hv : pview parameter data out.2 (m, ρ) = viewOf u := pview_of_pcache (q := (m, ρ)) h0
    simp only [List.map_cons, List.map_nil, hv, add_zero]
    rw [show ((([viewOf u] : List View)) : Multiset View) = {viewOf u} from rfl]
    have hbase : X d ≤ X (d + {viewOf u}) := hX _ _ (Multiset.le_add_right _ _)
    rw [← add_tsub_cancel_of_le hbase]
    refine add_le_add le_rfl (le_trans ?_ le_self_add)
    unfold freshNewWeight
    rw [ite_eq_left (by rw [hres]; rfl)]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun ρ' => if s.cache (blk parameter data m ρ') = none then
      (pcache parameter data m out.2 ρ').elim 0 (fun w =>
        if Landed parameter (blockIndex (w firstCall)) then X (d + {viewOf w}) - X d else 0) else 0)
      (fun _ _ => bot_le) (Finset.mem_univ ρ))
    simp only [hs0, h0, Option.elim, ite_true, ite_eq_left hl]
  · rw [hnew, hpool]
    simp only [Finset.toList_empty, List.map_nil, Multiset.coe_nil, add_zero]
    have hbase : X d ≤ X (d + {viewOf u}) := hX _ _ (Multiset.le_add_right _ _)
    rw [← add_tsub_cancel_of_le hbase]
    refine add_le_add le_rfl (le_trans ?_ le_add_self)
    unfold outWeight
    rw [hres, hr]
    simp only
    rw [hsig, h0]
    simp only [Option.elim, pairWeight, hs0, reduceCtorEq, ite_false]
    have hne : s.cache (blk parameter data m sig.randomness) ≠ none := by
      rw [hsig, hs0]; exact Option.some_ne_none _
    have hx := hex sig hr hne
    rw [hsig] at hx
    rw [ite_eq_right hx]

variable (parameter data m)

/-- The base value and the averaged walks of a message are below its group after one fresh slot. -/
theorem walk_avg_le_grpM {X : Multiset View → ℝ≥0∞} (hX : Monotone' X) (s : State) (d : Multiset View)
    (excl : Pair → Prop) :
    X d + (Fintype.card Randomness : ℝ≥0∞)⁻¹ * ∑ start, walk (nextRand (data.steps m)) landing (stOf parameter data m s)
        (poolValue parameter data m s (fun ρ v => if excl (m, ρ) then 0 else X (d + {v}) - X d))
        (freshAvg Finset.univ (fun v => X (d + {v}) - X d)) 0 digestAttemptLimit start ≤
      grpM parameter data s excl m (fun e => freshAvg Finset.univ fun v => X (e + {v})) d := by
  set gf : View → ℝ≥0∞ := fun v => X (d + {v}) - X d with hgf
  set gp : Randomness → View → ℝ≥0∞ := fun ρ v => if excl (m, ρ) then 0 else X (d + {v}) - X d with hgp
  set c := (Fintype.card Randomness : ℝ≥0∞)⁻¹ with hc
  have hcard : c * (Fintype.card Randomness : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  have hUX : ∀ e, X e ≤ freshAvg Finset.univ (fun v => X (e + {v})) := by
    intro e
    calc X e = freshAvg Finset.univ (fun _ : View => X e) := (freshAvg_const _ Finset.univ_nonempty _).symm
      _ ≤ _ := freshAvg_mono _ fun v _ => hX _ _ (Multiset.le_add_right _ _)
  -- the base value joins every walk
  have hbase : X d = c * ∑ start : Randomness, walk (nextRand (data.steps m)) landing (stOf parameter data m s) (fun _ => X d)
      (X d) (X d) digestAttemptLimit start := by
    simp only [walk_const landing_le_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, hcard, one_mul]
  rw [hbase, ← mul_add, ← Finset.sum_add_distrib]
  unfold grpM grp gv
  refine mul_le_mul' le_rfl (Finset.sum_le_sum fun start _ => ?_)
  rw [← walk_add]
  refine walk_mono _ (fun ρ => ?_) ?_ ?_ _ start
  · -- a cached landed pair
    refine le_trans ?_ (hUX (d + extOf parameter data s excl m ρ))
    unfold poolValue extOf
    cases h0 : pcache parameter data m s ρ with
    | none =>
        simp only [Option.elim, add_zero]
        exact hX _ _ (Multiset.le_add_right _ _)
    | some u =>
        simp only [Option.elim]
        split_ifs with hl hx
        · simp only [hgp, ite_eq_left hx, add_zero, le_refl]
        · have hv : pview parameter data s (m, ρ) = viewOf u := pview_of_pcache (q := (m, ρ)) h0
          simp only [hgp, ite_eq_right hx, hv]
          rw [add_tsub_cancel_of_le (hX _ _ (Multiset.le_add_right _ _))]
        · rw [add_zero]
          exact hX _ _ (Multiset.le_add_right _ _)
        · rw [add_zero]
          exact hX _ _ (Multiset.le_add_right _ _)
  · -- a fresh pair
    have hfr : X d + freshAvg Finset.univ gf = freshAvg Finset.univ (fun v => X (d + {v})) := by
      calc X d + freshAvg Finset.univ gf = freshAvg Finset.univ (fun v => X d + gf v) := by
            rw [freshAvg_add, freshAvg_const _ Finset.univ_nonempty]
        _ = _ := by
            congr 1
            funext v
            exact add_tsub_cancel_of_le (hX _ _ (Multiset.le_add_right _ _))
    rw [hfr]
    split_ifs
    · exact le_rfl
    · calc freshAvg Finset.univ (fun v => X (d + {v}))
          = freshAvg Finset.univ (fun _ : View => freshAvg Finset.univ fun v => X (d + {v})) :=
            (freshAvg_const _ Finset.univ_nonempty _).symm
        _ ≤ _ := freshAvg_mono _ fun v' _ => freshAvg_mono _ fun v _ =>
            hX _ _ (add_le_add (Multiset.le_add_right _ _) le_rfl)
  · rw [add_zero]
    exact hUX d

/-- **One signing call, one term.** Averaged over the uniform start and the scan, the upper value of
a monotone function of the disclosures is at most the group of the message applied to that function
after one fresh slot. -/
theorem sign_term (hparse : ∀ ρ call, model.parse (GraphView.pblk parameter data m ρ call) = none)
    (hkind : ∀ ρ call, tg.kind (GraphView.pblk parameter data m ρ call) = .none)
    {X : Multiset View → ℝ≥0∞} (hX : Monotone' X) (s : State) (hinv : PairInv parameter data m s)
    (d : Multiset View) (excl : Pair → Prop) (budget : ℕ) :
    ∑' out, Pr{let x ← (interp tg initial model
          ((liftM ($ᵗ Randomness : ProbComp Randomness) : OracleComp CostSpec Randomness) >>= fun start =>
            signCostSourceLoop parameter data m (data.step m) digestAttemptLimit start) budget s)}[x = out] *
        (X d + (freshNewWeight parameter data m s (fun v => X (d + {v}) - X d) out +
          outWeight parameter data m s 0 (fun ρ v => if excl (m, ρ) then 0 else X (d + {v}) - X d) out)) ≤
      grpM parameter data s excl m (fun e => freshAvg Finset.univ fun v => X (e + {v})) d := by
  set gf : View → ℝ≥0∞ := fun v => X (d + {v}) - X d with hgf
  set gp : Randomness → View → ℝ≥0∞ := fun ρ v => if excl (m, ρ) then 0 else X (d + {v}) - X d with hgp
  set c := (Fintype.card Randomness : ℝ≥0∞)⁻¹ with hc
  -- the scan part
  have hscan : ∑' out, Pr{let x ← (interp tg initial model
        ((liftM ($ᵗ Randomness : ProbComp Randomness) : OracleComp CostSpec Randomness) >>= fun start =>
          signCostSourceLoop parameter data m (data.step m) digestAttemptLimit start) budget s)}[x = out] *
        (freshNewWeight parameter data m s gf out + outWeight parameter data m s 0 gp out) ≤
      c * ∑ start, walk (nextRand (data.steps m)) landing (stOf parameter data m s) (poolValue parameter data m s gp)
        (freshAvg Finset.univ gf) 0 digestAttemptLimit start := by
    rw [interp_liftProb_bind, OracleComp.tsum_prEvent_bind_mul]
    have hpr : ∀ ρ, Pr{let x ← ($ᵗ Randomness : ProbComp Randomness)}[x = ρ] = c := by
      intro ρ
      rw [SampleableType.prEvent_uniformSample_eq_singleton]
    simp only [hpr]
    rw [ENNReal.tsum_mul_left, tsum_fintype]
    refine mul_le_mul' le_rfl (Finset.sum_le_sum fun start _ => ?_)
    exact scan_bound_comb tg initial model parameter data m hparse hkind s hinv gf gp digestAttemptLimit
      (by unfold digestAttemptLimit; norm_num) budget start
  have hsum : ∑' out, Pr{let x ← (interp tg initial model
        ((liftM ($ᵗ Randomness : ProbComp Randomness) : OracleComp CostSpec Randomness) >>= fun start =>
          signCostSourceLoop parameter data m (data.step m) digestAttemptLimit start) budget s)}[x = out] *
        (X d + (freshNewWeight parameter data m s gf out + outWeight parameter data m s 0 gp out)) ≤
      X d + c * ∑ start, walk (nextRand (data.steps m)) landing (stOf parameter data m s) (poolValue parameter data m s gp)
        (freshAvg Finset.univ gf) 0 digestAttemptLimit start := by
    rw [tsum_congr fun out => mul_add _ _ _, tsum_add, ENNReal.tsum_mul_right]
    exact add_le_add (mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)) hscan
  exact hsum.trans (walk_avg_le_grpM parameter data m hX s d excl)

end SignScan

end FORS.Security.ForsPotential
end

end

-- FORS/CoverPotential/OneCoin.lean
section

@[expose] public section

/-! The FORS potential of the scan signer `R = R0 + i δ`, for adversaries that never request a
signature on the same message twice. A term with base function `f` is forecast by
`creations … (fun I => grpAll s excl (live messages) (virtualOnce … f n I) d) k []`: the future pairs
are independent coins on uniform views, the cached pairs of the messages not yet signed act through
the groups of their messages. A new pair is paid by one future pair (`grpAll_probe`), a signing call
by one fresh slot (`sign_term`). -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.ForsPotential

variable [Params]

open FORS.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner
  FORS.Base.Domination Common.LoopWalk FORS.LoopWalk

attribute [local instance] Classical.propDecidable

/-- A monotone and finite base function. -/
def MonoFin (f : Multiset View → ℝ≥0∞) : Prop := Monotone' f ∧ ∀ D, f D ≠ ⊤

theorem witness_props (v : View) : MonoFin (witnessFn v) := ⟨witnessFn_mono v, witnessFn_ne_top v⟩

theorem excess_props (b0 : ℝ≥0∞) : MonoFin (excess b0) := ⟨excess_monoP b0, excess_ne_top b0⟩

section Terms

variable (parameter : PublicParameter) (data : PublicData)

/-- No signing request so far was for the message. -/
def MsgLive (L : QueryLog SigningSpec) (m : Message) : Prop := ∀ entry ∈ L, entry.1 ≠ m

/-- The listed messages that were not signed: their groups are in the future. -/
noncomputable def live (L : QueryLog SigningSpec) (Ms : List Message) : List Message :=
  Ms.filter fun m => decide (MsgLive L m)

/-- Every message with a cached digest is listed. -/
structure MInv (s : State) (Ms : List Message) : Prop where
  nodup : Ms.Nodup
  mem : ∀ m ρ, s.cache (blk parameter data m ρ) ≠ none → m ∈ Ms

/-- The list after a digest query of a message. -/
noncomputable def addMsg (Ms : List Message) (m : Message) : List Message := if m ∈ Ms then Ms else m :: Ms

variable (w : ℝ≥0∞)

/-- The base of a term: the groups of the live messages on the one-coin future of the future pairs. -/
noncomputable def termBase (s : State) (Ms : List Message) (L : QueryLog SigningSpec) (excl : Pair → Prop)
    (f : Multiset View → ℝ≥0∞) (d : Multiset View) (n : ℕ) (I : List View) : ℝ≥0∞ :=
  grpAll parameter data s excl (live L Ms) (virtualOnce Finset.univ w f n I) d

/-- **The forecast of a term.** -/
noncomputable def termO (s : State) (Ms : List Message) (L : QueryLog SigningSpec) (excl : Pair → Prop)
    (f : Multiset View → ℝ≥0∞) (d : Multiset View) (n k : ℕ) : ℝ≥0∞ :=
  creations Finset.univ landing (termBase parameter data w s Ms L excl f d n) k []

end Terms

section TermBasic

variable {parameter : PublicParameter} {data : PublicData} {w : ℝ≥0∞}

theorem live_nodup (L : QueryLog SigningSpec) {Ms : List Message} (h : Ms.Nodup) : (live L Ms).Nodup := h.filter _

theorem mem_live {L : QueryLog SigningSpec} {Ms : List Message} {m : Message} :
    m ∈ live L Ms ↔ m ∈ Ms ∧ MsgLive L m := by
  unfold live; simp

theorem termBase_cons (hw : w ≤ 1) {f : Multiset View → ℝ≥0∞} (hf : MonoFin f) (s : State) (Ms : List Message)
    (L : QueryLog SigningSpec) (excl : Pair → Prop) (d : Multiset View) (n : ℕ) (v : View) (I : List View) :
    termBase parameter data w s Ms L excl f d n I ≤ termBase parameter data w s Ms L excl f d n (v :: I) :=
  grpAll_le_of_le s excl (fun e => virtualOnce_le_consM hw hf.1 n I v e) _ d

theorem termBase_perm {f : Multiset View → ℝ≥0∞} (s : State) (Ms : List Message)
    (L : QueryLog SigningSpec) (excl : Pair → Prop) (d : Multiset View) (n : ℕ) (I I' : List View) (h : I.Perm I') :
    termBase parameter data w s Ms L excl f d n I = termBase parameter data w s Ms L excl f d n I' :=
  grpAll_congr s excl (fun e => virtualOnce_perm n h e) _ d

/-- More future pairs, a larger forecast. -/
theorem termO_mono (hw : w ≤ 1) {f : Multiset View → ℝ≥0∞} (hf : MonoFin f) (s : State) (Ms : List Message)
    (L : QueryLog SigningSpec) (excl : Pair → Prop) (d : Multiset View) (n : ℕ) {k k' : ℕ} (hk : k ≤ k') :
    termO parameter data w s Ms L excl f d n k ≤ termO parameter data w s Ms L excl f d n k' :=
  creations_mono_count Finset.univ_nonempty landing_le_one (termBase_cons hw hf s Ms L excl d n)
    (termBase_perm s Ms L excl d n) hk []

/-- The base value is below its forecast. -/
theorem base_le_termO (hw : w ≤ 1) {f : Multiset View → ℝ≥0∞} (hf : MonoFin f) (s : State) (Ms : List Message)
    (L : QueryLog SigningSpec) (excl : Pair → Prop) (d : Multiset View) (n k : ℕ) :
    f d ≤ termO parameter data w s Ms L excl f d n k := by
  calc f d ≤ virtualOnce Finset.univ w f n [] d := base_le_virtualOnceM Finset.univ_nonempty hw hf.1 n [] d
    _ ≤ termBase parameter data w s Ms L excl f d n [] := le_grpAll s excl (virtualOnce_mono hf.1 n []) _ d
    _ ≤ _ := termO_mono hw hf s Ms L excl d n (Nat.zero_le k)

/-- Excluding more pairs lowers the forecast. -/
theorem grpAll_excl_mono (s : State) {excl excl' : Pair → Prop} (h : ∀ q, excl q → excl' q)
    {F : Multiset View → ℝ≥0∞} (hF : Monotone' F) :
    ∀ (Ms : List Message) (d : Multiset View),
      grpAll parameter data s excl' Ms F d ≤ grpAll parameter data s excl Ms F d
  | [], _ => le_rfl
  | m :: Ms, d => by
      simp only [grpAll, grpM]
      refine le_trans (grp_le_of_le _ _ (grpAll_excl_mono s h hF Ms) d) ?_
      refine grp_ext_mono _ (fun ρ => ?_) (grpAll_mono s excl hF Ms) d
      unfold extOf
      by_cases hx : excl (m, ρ)
      · rw [ite_eq_left hx, ite_eq_left (h _ hx)]
      · rw [ite_eq_right hx]
        split_ifs
        · exact bot_le
        · exact le_rfl

theorem termO_excl_mono {f : Multiset View → ℝ≥0∞} (hf : MonoFin f) (s : State) (Ms : List Message)
    (L : QueryLog SigningSpec) {excl excl' : Pair → Prop} (h : ∀ q, excl q → excl' q) (d : Multiset View) (n k : ℕ) :
    termO parameter data w s Ms L excl' f d n k ≤ termO parameter data w s Ms L excl f d n k :=
  creations_mono (fun I => grpAll_excl_mono s h (virtualOnce_mono hf.1 n I) _ d) k []

/-- A new candidate's forecast is at most the baseline plus one excess. -/
theorem fresh_forecastO (hw : w ≤ 1) (b0 : ℝ≥0∞) (s : State) (Ms : List Message) (L : QueryLog SigningSpec)
    (excl : Pair → Prop) (d : Multiset View) (n k : ℕ) :
    landing * freshAvg Finset.univ (fun v => termO parameter data w s Ms L excl (witnessFn v) d n k) ≤
      b0 + termO parameter data w s Ms L excl (excess b0) d n k := by
  have hU : (Finset.univ : Finset View).Nonempty := Finset.univ_nonempty
  unfold termO
  rw [← creations_freshAvg, ← creations_const_mul]
  have hpt : ∀ J, landing * freshAvg Finset.univ (fun v => termBase parameter data w s Ms L excl (witnessFn v) d n J) ≤
      b0 + termBase parameter data w s Ms L excl (excess b0) d n J := by
    intro J
    unfold termBase
    rw [← grpAll_freshAvg, ← grpAll_const_mul]
    calc grpAll parameter data s excl (live L Ms)
          (fun e => landing * freshAvg Finset.univ fun v => virtualOnce Finset.univ w (witnessFn v) n J e) d
        ≤ grpAll parameter data s excl (live L Ms)
          (fun e => b0 + virtualOnce Finset.univ w (excess b0) n J e) d := by
          refine grpAll_le_of_le s excl (fun e => ?_) _ d
          rw [← virtualOnce_freshAvg hU, ← virtualOnce_const_mul]
          calc virtualOnce Finset.univ w (fun D => landing * freshAvg Finset.univ fun v => witnessFn v D) n J e
              ≤ virtualOnce Finset.univ w (fun D => b0 + excess b0 D) n J e :=
                virtualOnce_mono_base (fun D => show price D ≤ b0 + (price D - b0) from le_add_tsub) n J e
            _ = b0 + virtualOnce Finset.univ w (excess b0) n J e := by
                rw [virtualOnce_add hU (fun _ => b0) (excess b0), virtualOnce_const hU hw]
      _ = _ := by
          rw [grpAll_add s excl (fun _ => b0), grpAll_const]
  calc creations Finset.univ landing (fun J => landing * freshAvg Finset.univ fun v =>
        termBase parameter data w s Ms L excl (witnessFn v) d n J) k []
      ≤ creations Finset.univ landing (fun J => b0 + termBase parameter data w s Ms L excl (excess b0) d n J) k [] :=
        creations_mono hpt k []
    _ = _ := by rw [creations_add (fun _ => b0), creations_const Finset.univ_nonempty landing_le_one]

end TermBasic

/-! ### A new pair, one term -/

section NewPairTerm

variable (parameter : PublicParameter) (data : PublicData)

/-- The coin `w` pays the creation rate of the scan signer through the mass that the group of the
message leaves on the identity. -/
def Rate (w : ℝ≥0∞) (s : State) (m : Message) : Prop :=
  (Fintype.card Randomness : ℝ≥0∞)⁻¹ * ((1 - landing) + 1) ≤ landing * w * idMassM parameter data s m

variable {parameter data} {w : ℝ≥0∞}

theorem addMsg_nodup {Ms : List Message} (h : Ms.Nodup) (m : Message) : (addMsg Ms m).Nodup := by
  unfold addMsg
  split_ifs with hm
  · exact h
  · exact List.nodup_cons.2 ⟨hm, h⟩

theorem mem_addMsg_self (Ms : List Message) (m : Message) : m ∈ addMsg Ms m := by
  unfold addMsg
  split_ifs with hm
  · exact hm
  · exact List.mem_cons_self ..

theorem mem_addMsg_of_mem {Ms : List Message} {m m' : Message} (h : m' ∈ Ms) : m' ∈ addMsg Ms m := by
  unfold addMsg
  split_ifs
  · exact h
  · exact List.mem_cons_of_mem _ h

/-- Listing one more message does not change the groups: it has no cached digest yet. -/
theorem grpAll_addMsg {s : State} {Ms : List Message} (hM : MInv parameter data s Ms) (L : QueryLog SigningSpec)
    (excl : Pair → Prop) (m : Message) (F : Multiset View → ℝ≥0∞) (d : Multiset View) :
    grpAll parameter data s excl (live L (addMsg Ms m)) F d = grpAll parameter data s excl (live L Ms) F d := by
  unfold addMsg
  split_ifs with hm
  · rfl
  · have hun : ∀ ρ, s.cache (blk parameter data m ρ) = none := by
      intro ρ
      by_contra h
      exact hm (hM.mem m ρ h)
    unfold live
    rw [List.filter_cons]
    split_ifs
    · exact grpM_untouched s excl m hun _ d
    · rfl

theorem termO_addMsg {s : State} {Ms : List Message} (hM : MInv parameter data s Ms) (L : QueryLog SigningSpec)
    (excl : Pair → Prop) (m : Message) (f : Multiset View → ℝ≥0∞) (d : Multiset View) (n k : ℕ) :
    termO parameter data w s (addMsg Ms m) L excl f d n k = termO parameter data w s Ms L excl f d n k := by
  unfold termO
  congr 1
  funext I
  exact grpAll_addMsg hM L excl m _ d

/-- The listed messages after a new pair. -/
theorem minv_withPair {s : State} {Ms : List Message} (hM : MInv parameter data s Ms) (p : Pair) (u : DigestCall → HashOutput) :
    MInv parameter data (withPair parameter data s p u) (addMsg Ms p.1) := by
  refine ⟨addMsg_nodup hM.nodup _, fun m ρ h => ?_⟩
  by_cases hq : (m, ρ) = p
  · rw [← hq]; exact mem_addMsg_self _ _
  · have h' : (withPair parameter data s p u).cache (blk parameter data m ρ) = s.cache (blk parameter data m ρ) :=
      withPair_other_pair s p (m, ρ) hq u firstCall
    rw [h'] at h
    exact mem_addMsg_of_mem (hM.mem m ρ h)

/-- **A new pair, one term.** In the mean the forecast of a term after the block of a new pair is at
most its forecast with one more future pair. -/
theorem termO_newPair (hw : w ≤ 1) {f : Multiset View → ℝ≥0∞} (hf : MonoFin f) {s : State} {Ms : List Message}
    (hM : MInv parameter data s Ms) (p : Pair) (hp0 : s.cache (pblk parameter data p firstCall) = none)
    (L : QueryLog SigningSpec) (excl : Pair → Prop) (hrate : MsgLive L p.1 → Rate parameter data w s p.1)
    (d : Multiset View) (n k : ℕ) :
    pairE (fun u => termO parameter data w (withPair parameter data s p u) (addMsg Ms p.1) L excl f d n k) ≤
      termO parameter data w s Ms L excl f d n (k + 1) := by
  rw [← termO_addMsg hM L excl p.1 f d n (k + 1)]
  set Ms' := addMsg Ms p.1 with hMs'
  have hnd : (live L Ms').Nodup := live_nodup L (addMsg_nodup hM.nodup _)
  by_cases hlive : MsgLive L p.1
  · have hmem : p.1 ∈ live L Ms' := mem_live.2 ⟨mem_addMsg_self _ _, hlive⟩
    unfold termO pairE
    rw [creations_tsum, ← creations_one]
    refine creations_mono (fun I => ?_) k []
    exact grpAll_probe hw hf.1 hf.2 s p hp0 excl (live L Ms') hnd hmem (hrate hlive) n I d
  · have hnot : p.1 ∉ live L Ms' := fun h => hlive (mem_live.1 h).2
    have hsame : ∀ u, termO parameter data w (withPair parameter data s p u) Ms' L excl f d n k =
        termO parameter data w s Ms' L excl f d n k := by
      intro u
      unfold termO
      congr 1
      funext I
      exact grpAll_withPair_other s p u excl _ _ hnot d
    simp only [hsame, pairE_const]
    exact termO_mono hw hf s Ms' L excl d n (Nat.le_succ k)

/-- **The new candidate.** A new landed pair that is excluded stops the walks of its message
without disclosing anything: its forecast in the new state is at most its forecast in the old one. -/
theorem termO_stop {f : Multiset View → ℝ≥0∞} (hf : MonoFin f) {s : State} {Ms : List Message}
    (hM : MInv parameter data s Ms) (p : Pair) (hp0 : s.cache (pblk parameter data p firstCall) = none)
    (L : QueryLog SigningSpec) (excl : Pair → Prop) (hx : excl p) (u : DigestCall → HashOutput)
    (hl : Landed parameter (blockIndex (u firstCall))) (d : Multiset View) (n k : ℕ) :
    termO parameter data w (withPair parameter data s p u) (addMsg Ms p.1) L excl f d n k ≤
      termO parameter data w s Ms L excl f d n k := by
  rw [← termO_addMsg hM L excl p.1 f d n k]
  set Ms' := addMsg Ms p.1 with hMs'
  have hnd : (live L Ms').Nodup := live_nodup L (addMsg_nodup hM.nodup _)
  unfold termO
  refine creations_mono (fun I => ?_) k []
  unfold termBase
  by_cases hmem : p.1 ∈ live L Ms'
  · set rest := (live L Ms').erase p.1 with hrest
    have hperm : (live L Ms').Perm (p.1 :: rest) := List.perm_cons_erase hmem
    have hnot : p.1 ∉ rest := fun h => (List.Nodup.mem_erase_iff hnd).1 h |>.1 rfl
    have hst : stOf parameter data p.1 s p.2 = .fresh := by
      have h : s.cache (blk parameter data p.1 p.2) = none := hp0
      simp [stOf, h]
    rw [grpAll_perm _ excl _ hperm d, grpAll_perm _ excl _ hperm d]
    simp only [grpAll]
    rw [grpM_withPair_self, ite_eq_left hl, ite_eq_left hx,
      grp_congr _ _ (fun e => grpAll_withPair_other s p u excl (virtualOnce Finset.univ w f n I) rest hnot e) d]
    exact grp_stop_le landing_le_one Finset.univ_nonempty _ _
      (grpAll_mono s excl (virtualOnce_mono hf.1 n I) rest) d p.2 hst
  · exact le_of_eq (grpAll_withPair_other s p u excl _ _ hmem d)

end NewPairTerm

/-! ### The potential -/

section DefsO

variable (parameter : PublicParameter) (data : PublicData) (w b0 : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))

/-- The forecast of a candidate: its own pair discloses nothing for it. -/
noncomputable def candValueO (s : State) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View)
    (n k : ℕ) (p : Pair) : ℝ≥0∞ :=
  termO parameter data w s Ms L (· = p) (witnessFn (pview parameter data s p)) d n k

/-- The excess forecast of a new pair. -/
noncomputable def hValueO (s : State) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View) (n k : ℕ) :
    ℝ≥0∞ :=
  termO parameter data w s Ms L (fun _ => False) (excess b0) d n k

/-- The value of a candidate: one at a failing index, its forecast otherwise; zero once signed. -/
noncomputable def candO (s : State) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View) (n k : ℕ)
    (p : Pair) : ℝ≥0∞ :=
  if Unsigned L p then
    (if (pview parameter data s p).1 ∈ Fail then 1 else candValueO parameter data w s Ms L d n k p)
  else 0

/-- The potential without the hit and transcript tests. -/
noncomputable def coreO (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec)
    (d : Multiset View) (n k : ℕ) : ℝ≥0∞ :=
  (P.map (candO parameter data w Fail s Ms L d n k)).sum +
    k * (hValueO parameter data w b0 s Ms L d n k + failMass Fail) + n * failMass Fail

/-- The cached landed pairs of the messages that were not signed. -/
noncomputable def livePairs (L : QueryLog SigningSpec) (P : List Pair) : List Pair :=
  P.filter fun q => decide (MsgLive L q.1)

/-- **The cap on the landed pairs** as an exact martingale: it is at least one as soon as `Lmax`
pairs of unsigned messages landed, and a new pair keeps its mean. -/
noncomputable def lam (Lmax ℓ k : ℕ) : ℝ≥0∞ :=
  ((65 : ℝ≥0∞) / 64) ^ ℓ * (1 + landing / 64) ^ k * ((64 : ℝ≥0∞) / 65) ^ Lmax

variable (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)

/-- **The potential.** -/
noncomputable def potO (Lmax : ℕ) (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec)
    (d : Multiset View) (k : ℕ) : ℝ≥0∞ :=
  (if Realized tg initial s ∨ signatureLimit < L.length then 0
    else coreO parameter data w b0 Fail s P Ms L d (signatureLimit - L.length) k) +
  lam Lmax (livePairs L P).length k

/-- **The fair-rate hypotheses of the scan signer.** With at most `Cmax` cached digests and `Lmax`
cached landed pairs of a message, the coin `w` pays `(2 − landing)/2^128` through the mass that the
group leaves on the identity. -/
structure FairS (Cmax Lmax : ℕ) : Prop where
  le_one : w ≤ 1
  rate : (Fintype.card Randomness : ℝ≥0∞)⁻¹ * ((1 - landing) + 1) ≤
    w * (landing - (landing * (Cmax * (Fintype.card Randomness : ℝ≥0∞)⁻¹) +
      Lmax * (1 - landing) * (Fintype.card Randomness : ℝ≥0∞)⁻¹))

end DefsO

section Cap

variable {parameter : PublicParameter} {data : PublicData} {w : ℝ≥0∞}

theorem ratio_mul : ((65 : ℝ≥0∞) / 64) * ((64 : ℝ≥0∞) / 65) = 1 := by
  rw [← mul_div_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num),
    ENNReal.div_self (by norm_num) (by norm_num)]

theorem one_le_ratio : (1 : ℝ≥0∞) ≤ (65 : ℝ≥0∞) / 64 := by
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  norm_num

/-- As many landed pairs as the cap: the cap term is at least one. -/
theorem one_le_lam {Lmax ℓ : ℕ} (h : Lmax ≤ ℓ) (k : ℕ) : 1 ≤ lam Lmax ℓ k := by
  unfold lam
  have h1 : (1 : ℝ≥0∞) ≤ (1 + landing / 64) ^ k := one_le_pow₀ le_self_add
  obtain ⟨e, he⟩ : ∃ e, ℓ = Lmax + e := ⟨ℓ - Lmax, by omega⟩
  rw [he, pow_add]
  calc (1 : ℝ≥0∞) = 1 * 1 * 1 := by simp
    _ ≤ ((65 : ℝ≥0∞) / 64) ^ e * (1 + landing / 64) ^ k * (((65 : ℝ≥0∞) / 64) ^ Lmax * ((64 : ℝ≥0∞) / 65) ^ Lmax) := by
        rw [← mul_pow, ratio_mul, one_pow]
        gcongr
        exact one_le_pow₀ one_le_ratio
    _ = _ := by ring

theorem lam_mono {Lmax ℓ ℓ' k k' : ℕ} (hℓ : ℓ ≤ ℓ') (hk : k ≤ k') :
    lam Lmax ℓ k ≤ lam Lmax ℓ' k' := by
  unfold lam
  gcongr
  · exact one_le_ratio
  · exact le_self_add

/-- **The cap term is a martingale under a new pair.** -/
theorem lam_newPair (parameter : PublicParameter) (Lmax ℓ k : ℕ) :
    pairE (fun u => if Landed parameter (blockIndex (u firstCall)) then lam Lmax (ℓ + 1) k else lam Lmax ℓ k) =
      lam Lmax ℓ (k + 1) := by
  have h := pairE_landed parameter (fun _ => lam Lmax (ℓ + 1) k) (lam Lmax ℓ k)
  rw [freshAvg_const _ Finset.univ_nonempty] at h
  rw [h]
  unfold lam
  have hstep : landing * ((65 : ℝ≥0∞) / 64) + (1 - landing) = 1 + landing / 64 := by
    have h65 : ((65 : ℝ≥0∞) / 64) = 1 + 1 / 64 := by
      rw [show (65 : ℝ≥0∞) = 64 + 1 by norm_num, ENNReal.add_div, ENNReal.div_self (by norm_num) (by norm_num)]
    rw [h65, mul_add, mul_one, add_right_comm, add_tsub_cancel_of_le landing_le_one, mul_one_div]
  calc landing * (((65 : ℝ≥0∞) / 64) ^ (ℓ + 1) * (1 + landing / 64) ^ k * ((64 : ℝ≥0∞) / 65) ^ Lmax) +
        (1 - landing) * (((65 : ℝ≥0∞) / 64) ^ ℓ * (1 + landing / 64) ^ k * ((64 : ℝ≥0∞) / 65) ^ Lmax)
      = ((65 : ℝ≥0∞) / 64) ^ ℓ * (1 + landing / 64) ^ k * ((64 : ℝ≥0∞) / 65) ^ Lmax *
          (landing * ((65 : ℝ≥0∞) / 64) + (1 - landing)) := by
        rw [pow_succ]
        ring
    _ = _ := by rw [hstep, pow_succ]; ring

/-- **The cap term keeps its mean** over the blocks of a new pair. -/
theorem pairE_lam_addPair (parameter : PublicParameter) (Lmax k : ℕ) (L : QueryLog SigningSpec)
    (P : List Pair) (p : Pair) :
    pairE (fun u => lam Lmax (livePairs L (addPair parameter P p u)).length k) ≤
      lam Lmax (livePairs L P).length (k + 1) := by
  by_cases hlive : MsgLive L p.1
  · have hl : ∀ u : DigestCall → HashOutput, lam Lmax (livePairs L (addPair parameter P p u)).length k =
        if Landed parameter (blockIndex (u firstCall)) then lam Lmax ((livePairs L P).length + 1) k
        else lam Lmax (livePairs L P).length k := by
      intro u
      unfold addPair livePairs
      split_ifs with hl
      · rw [List.filter_cons, ite_eq_left (by simpa using hlive), List.length_cons]
      · rfl
    simp only [hl]
    exact le_of_eq (lam_newPair parameter Lmax _ k)
  · have hl : ∀ u : DigestCall → HashOutput,
        lam Lmax (livePairs L (addPair parameter P p u)).length k = lam Lmax (livePairs L P).length k := by
      intro u
      unfold addPair livePairs
      split_ifs with hl
      · rw [List.filter_cons, ite_eq_right (by simpa using hlive)]
      · rfl
    simp only [hl, pairE_const]
    exact lam_mono le_rfl (Nat.le_succ k)

/-- The cached landed pairs of an unsigned message are live items. -/
theorem landedCount_le {s : State} {P : List Pair} (hP : PInv parameter data s P) (L : QueryLog SigningSpec)
    {m : Message} (hm : MsgLive L m) :
    landedCount parameter data m s ≤ (livePairs L P).length := by
  classical
  unfold landedCount
  have hnd : (livePairs L P).Nodup := hP.nodup.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card_of_injOn (fun ρ => (m, ρ)) (fun ρ hρ => ?_) (fun a _ b _ h => (Prod.ext_iff.1 h).2)
  rw [Finset.mem_coe, Finset.mem_filter] at hρ
  refine Finset.mem_coe.2 (List.mem_toFinset.2 ?_)
  unfold livePairs
  exact List.mem_filter.2 ⟨(hP.mem (m, ρ)).2 hρ.2, by simpa using hm⟩

/-- **The rate from the counts.** -/
theorem rate_of_fair {Cmax Lmax : ℕ} (hfair : FairS w Cmax Lmax) (s : State) (m : Message)
    (hC : cachedCount parameter data m s ≤ Cmax) (hL : landedCount parameter data m s ≤ Lmax) :
    Rate parameter data w s m := by
  classical
  unfold Rate
  refine le_trans hfair.rate ?_
  rw [show landing * w * idMassM parameter data s m = w * (landing * idMassM parameter data s m) by ring]
  refine mul_le_mul' le_rfl ?_
  have hid := idMass_ge (σ := (nextRand (data.steps m))) (p := landing) (A := digestAttemptLimit) landing_le_one
    (stOf parameter data m s)
    (fun x j h0 hj => nextRand_pow_ne (data.steps m) x j h0 (lt_trans hj (by unfold digestAttemptLimit; norm_num)))
  have hcc : (Finset.univ.filter fun r => stOf parameter data m s r ≠ .fresh).card = cachedCount parameter data m s := by
    unfold cachedCount
    refine congrArg Finset.card (Finset.filter_congr fun ρ _ => ?_)
    simp only [stOf]
    cases s.cache (blk parameter data m ρ) with
    | none => simp
    | some u0 => by_cases hl : Landed parameter (blockIndex u0) <;> simp [hl]
  have hlc : (Finset.univ.filter fun r => stOf parameter data m s r = .hit).card = landedCount parameter data m s := by
    unfold landedCount
    refine congrArg Finset.card (Finset.filter_congr fun ρ _ => ?_)
    simp only [stOf]
    cases s.cache (blk parameter data m ρ) with
    | none => simp
    | some u0 => by_cases hl : Landed parameter (blockIndex u0) <;> simp [hl]
  rw [hcc, hlc] at hid
  rw [tsub_le_iff_right]
  refine le_trans hid ?_
  unfold idMassM
  rw [add_assoc]
  gcongr

end Cap

/-! ### A new pair -/

section NewPairO

variable {parameter : PublicParameter} {data : PublicData} (w b0 : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))

theorem candO_mono (hw : w ≤ 1) (s : State) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View)
    (n : ℕ) {k k' : ℕ} (hk : k ≤ k') (p : Pair) :
    candO parameter data w Fail s Ms L d n k p ≤ candO parameter data w Fail s Ms L d n k' p := by
  unfold candO candValueO
  split_ifs
  · exact le_rfl
  · exact termO_mono hw (witness_props _) s Ms L _ d n hk
  · exact le_rfl

theorem hValueO_mono (hw : w ≤ 1) (s : State) (Ms : List Message) (L : QueryLog SigningSpec)
    (d : Multiset View) (n : ℕ) {k k' : ℕ} (hk : k ≤ k') :
    hValueO parameter data w b0 s Ms L d n k ≤ hValueO parameter data w b0 s Ms L d n k' :=
  termO_mono hw (excess_props b0) s Ms L _ d n hk

theorem coreO_mono (hw : w ≤ 1) (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec)
    (d : Multiset View) (n : ℕ) {k k' : ℕ} (hk : k ≤ k') :
    coreO parameter data w b0 Fail s P Ms L d n k ≤ coreO parameter data w b0 Fail s P Ms L d n k' := by
  unfold coreO
  refine add_le_add (add_le_add (List.sum_le_sum fun q _ => candO_mono w Fail hw s Ms L d n hk q) ?_) le_rfl
  exact mul_le_mul' (by exact_mod_cast hk) (add_le_add (hValueO_mono w b0 hw s Ms L d n hk) le_rfl)

/-- **A new pair.** Touching a new pair costs one future pair and at most the baseline. -/
theorem coreO_newPair (hw : w ≤ 1) {s : State} {P : List Pair} {Ms : List Message}
    (hP : PInv parameter data s P) (hM : MInv parameter data s Ms) {p : Pair}
    (hp0 : s.cache (pblk parameter data p firstCall) = none) (L : QueryLog SigningSpec)
    (hrate : MsgLive L p.1 → Rate parameter data w s p.1) (d : Multiset View) (n k : ℕ) :
    pairE (fun u => coreO parameter data w b0 Fail (withPair parameter data s p u)
      (addPair parameter P p u) (addMsg Ms p.1) L d n k) ≤
      coreO parameter data w b0 Fail s P Ms L d n (k + 1) + b0 := by
  set Ms' := addMsg Ms p.1 with hMs'
  set φ := failMass Fail with hφ
  have hpP := not_mem_of_fresh hP hp0
  set Wp : View → ℝ≥0∞ := fun v => termO parameter data w s Ms L (· = p) (witnessFn v) d n k with hWp
  set H := hValueO parameter data w b0 s Ms L d n (k + 1) with hH
  set S := (P.map (candO parameter data w Fail s Ms L d n (k + 1))).sum with hS
  -- the candidates of the old pairs
  have h2 : ∀ q ∈ P, pairE (fun u => candO parameter data w Fail (withPair parameter data s p u) Ms' L d n k q) ≤
      candO parameter data w Fail s Ms L d n (k + 1) q := by
    intro q hq
    have hqp : q ≠ p := fun h => hpP (h ▸ hq)
    have hv : ∀ u, pview parameter data (withPair parameter data s p u) q = pview parameter data s q :=
      fun u => pview_withPair_other s p q hqp u
    unfold candO candValueO
    simp only [hv]
    split_ifs
    · simp only [pairE_const, le_refl]
    · exact termO_newPair hw (witness_props _) hM p hp0 L _ hrate d n k
    · simp only [pairE_const, le_refl]
  -- the candidate of the new pair
  have hnew : ∀ u, Landed parameter (blockIndex (u firstCall)) →
      candO parameter data w Fail (withPair parameter data s p u) Ms' L d n k p ≤
        (if (viewOf u).1 ∈ Fail then 1 else 0) + Wp (viewOf u) := by
    intro u hl
    unfold candO candValueO
    rw [pview_withPair_self]
    by_cases hu : Unsigned L p
    · rw [ite_eq_left hu]
      by_cases hF : (viewOf u).1 ∈ Fail
      · rw [ite_eq_left hF, ite_eq_left hF]
        exact le_self_add
      · rw [ite_eq_right hF, ite_eq_right hF, zero_add]
        exact termO_stop (witness_props _) hM p hp0 L (· = p) rfl u hl d n k
    · rw [ite_eq_right hu]
      exact bot_le
  have hpoint : ∀ u, coreO parameter data w b0 Fail (withPair parameter data s p u)
      (addPair parameter P p u) Ms' L d n k ≤
      ((if Landed parameter (blockIndex (u firstCall)) then (fun v : View => (if v.1 ∈ Fail then 1 else 0) + Wp v) (viewOf u)
          else 0) +
        (P.map fun q => candO parameter data w Fail (withPair parameter data s p u) Ms' L d n k q).sum) +
      k * (hValueO parameter data w b0 (withPair parameter data s p u) Ms' L d n k + φ) + n * φ := by
    intro u
    unfold coreO
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    unfold addPair
    by_cases hl : Landed parameter (blockIndex (u firstCall))
    · rw [ite_eq_left hl, ite_eq_left hl, List.map_cons, List.sum_cons]
      exact add_le_add (hnew u hl) le_rfl
    · rw [ite_eq_right hl, ite_eq_right hl, zero_add]
  refine le_trans (pairE_mono hpoint) ?_
  simp only [pairE_add, pairE_const_mul, pairE_const, pairE_list_sum]
  have h1 : pairE (fun u => if Landed parameter (blockIndex (u firstCall)) then
      (fun v : View => (if v.1 ∈ Fail then 1 else 0) + Wp v) (viewOf u) else 0) =
      landing * (φ + freshAvg Finset.univ Wp) := by
    rw [pairE_landed parameter (fun v => (if v.1 ∈ Fail then 1 else 0) + Wp v) 0, mul_zero, add_zero, freshAvg_add]
    rfl
  have h3 : pairE (fun u => hValueO parameter data w b0 (withPair parameter data s p u) Ms' L d n k) ≤ H :=
    termO_newPair hw (excess_props b0) hM p hp0 L _ hrate d n k
  have hfresh : landing * freshAvg Finset.univ Wp ≤ b0 + H := by
    refine le_trans (fresh_forecastO hw b0 s Ms L (· = p) d n k) (add_le_add le_rfl ?_)
    refine le_trans (termO_excl_mono (excess_props b0) s Ms L (fun _ h => False.elim h) d n k) ?_
    exact hValueO_mono w b0 hw s Ms L d n (Nat.le_succ k)
  have hφ1 : landing * φ ≤ φ := mul_le_of_le_one_left' landing_le_one
  have hSle : (P.map fun q => pairE fun u => candO parameter data w Fail (withPair parameter data s p u) Ms' L d n k q).sum ≤
      S := List.sum_le_sum fun q hq => h2 q hq
  rw [h1]
  unfold coreO
  calc landing * (φ + freshAvg Finset.univ Wp) +
        (P.map fun q => pairE fun u => candO parameter data w Fail (withPair parameter data s p u) Ms' L d n k q).sum +
        k * (pairE (fun u => hValueO parameter data w b0 (withPair parameter data s p u) Ms' L d n k) + φ) + n * φ
      ≤ φ + (b0 + H) + S + k * (H + φ) + n * φ := by
        rw [mul_add]
        gcongr
    _ = S + ((k : ℝ≥0∞) + 1) * (H + φ) + n * φ + b0 := by ring
    _ = _ := by push_cast; ring

end NewPairO

/-! ### Order and congruence -/

section OrderO

variable {parameter : PublicParameter} {data : PublicData} (w b0 : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))

/-- Without a new pair, an ordinary query keeps every index block. A later call of a pair whose
index block is cached but did not land may be new, so only the index blocks are kept. -/
theorem same_blocks {x : HashInput} {s s' : State} (hext : Extends s s') (hother : ∀ y, y ≠ x → s'.cache y = s.cache y)
    (hnot : ¬∃ (p : Pair) (call : DigestCall), x = pblk parameter data p call ∧
      s.cache (pblk parameter data p firstCall) = none) (q : Pair) :
    s'.cache (pblk parameter data q firstCall) = s.cache (pblk parameter data q firstCall) := by
  by_cases hx : x = pblk parameter data q firstCall
  · by_cases hn : s.cache (pblk parameter data q firstCall) = none
    · exact absurd ⟨q, firstCall, hx, hn⟩ hnot
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hn
      rw [hv]; exact hext.1 _ v hv
  · exact hother _ (Ne.symm hx)

/-- A landed pair keeps every one of its blocks in a grown state. -/
theorem landed_blocks {s s' : State} (hext : Extends s s') {P : List Pair}
    (hP : PInv parameter data s P) {q : Pair} (hq : LandedIn parameter data s q) (call : DigestCall) :
    s'.cache (pblk parameter data q call) = s.cache (pblk parameter data q call) := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hP.all q hq call)
  rw [hv]; exact hext.1 _ v hv

/-- The groups see the state only through the index blocks and the views of the landed pairs: the
disclosure of a group is read at its hits alone. -/
theorem grpAll_blocks {s s' : State}
    (h : ∀ q, s'.cache (pblk parameter data q firstCall) = s.cache (pblk parameter data q firstCall))
    (hv : ∀ q, LandedIn parameter data s q → ∀ call,
      s'.cache (pblk parameter data q call) = s.cache (pblk parameter data q call))
    (excl : Pair → Prop) (F : Multiset View → ℝ≥0∞) :
    ∀ (Ms : List Message) (d : Multiset View), grpAll parameter data s' excl Ms F d = grpAll parameter data s excl Ms F d
  | [], _ => rfl
  | m :: Ms, d => by
      have hst : stOf parameter data m s' = stOf parameter data m s := by
        funext ρ
        have := h (m, ρ)
        simp only [stOf]
        rw [show s'.cache (blk parameter data m ρ) = s.cache (blk parameter data m ρ) from this]
      have hx : ∀ ρ, stOf parameter data m s ρ = .hit →
          extOf parameter data s' excl m ρ = extOf parameter data s excl m ρ := by
        intro ρ hρ
        unfold extOf
        rw [pview_congr parameter data (hv (m, ρ) (landedIn_of_stOf_hit hρ))]
      simp only [grpAll, grpM]
      rw [grp_congr _ _ (fun e => grpAll_blocks h hv excl F Ms e) d, hst]
      exact grp_congr_ext _ hx _ d

theorem termO_blocks {s s' : State}
    (h : ∀ q, s'.cache (pblk parameter data q firstCall) = s.cache (pblk parameter data q firstCall))
    (hv : ∀ q, LandedIn parameter data s q → ∀ call,
      s'.cache (pblk parameter data q call) = s.cache (pblk parameter data q call))
    (Ms : List Message) (L : QueryLog SigningSpec) (excl : Pair → Prop) (f : Multiset View → ℝ≥0∞) (d : Multiset View)
    (n k : ℕ) : termO parameter data w s' Ms L excl f d n k = termO parameter data w s Ms L excl f d n k := by
  unfold termO
  congr 1
  funext I
  exact grpAll_blocks h hv excl _ _ d

theorem coreO_blocks {s s' : State}
    (h : ∀ q, s'.cache (pblk parameter data q firstCall) = s.cache (pblk parameter data q firstCall))
    (hv : ∀ q, LandedIn parameter data s q → ∀ call,
      s'.cache (pblk parameter data q call) = s.cache (pblk parameter data q call))
    {P : List Pair} (hPl : ∀ q ∈ P, LandedIn parameter data s q)
    (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View) (n k : ℕ) :
    coreO parameter data w b0 Fail s' P Ms L d n k = coreO parameter data w b0 Fail s P Ms L d n k := by
  have hpv : ∀ q ∈ P, pview parameter data s' q = pview parameter data s q :=
    fun q hq => pview_congr parameter data (hv q (hPl q hq))
  unfold coreO hValueO candO candValueO
  rw [termO_blocks w h hv, List.map_congr_left fun q hq => by rw [hpv q hq, termO_blocks w h hv]]

theorem minv_blocks {s s' : State}
    (h : ∀ q, s'.cache (pblk parameter data q firstCall) = s.cache (pblk parameter data q firstCall))
    {Ms : List Message} (hM : MInv parameter data s Ms) : MInv parameter data s' Ms :=
  ⟨hM.nodup, fun m ρ hne => hM.mem m ρ (by
    have h' : s'.cache (blk parameter data m ρ) = s.cache (blk parameter data m ρ) := h (m, ρ)
    rw [← h']
    exact hne)⟩

variable (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)

/-- A grown state with the same digest blocks has no larger potential. -/
theorem potO_grow (hw : w ≤ 1) (Lmax : ℕ) {s s' : State} (hext : Extends s s')
    (h : ∀ q, s'.cache (pblk parameter data q firstCall) = s.cache (pblk parameter data q firstCall))
    (hv : ∀ q, LandedIn parameter data s q → ∀ call,
      s'.cache (pblk parameter data q call) = s.cache (pblk parameter data q call))
    {P : List Pair} (hPl : ∀ q ∈ P, LandedIn parameter data s q)
    (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View) {k k' : ℕ} (hk : k ≤ k') :
    potO parameter data w b0 Fail tg initial Lmax s' P Ms L d k ≤ potO parameter data w b0 Fail tg initial Lmax s P Ms L d k' := by
  unfold potO
  refine add_le_add ?_ (lam_mono le_rfl hk)
  by_cases hr : Realized tg initial s' ∨ signatureLimit < L.length
  · rw [ite_eq_left hr]; exact bot_le
  · have hr' : ¬(Realized tg initial s ∨ signatureLimit < L.length) := fun h' =>
      hr (h'.imp (realized_of_extends tg initial hext) id)
    rw [ite_eq_right hr, ite_eq_right hr', coreO_blocks w b0 Fail h hv hPl]
    exact coreO_mono w b0 Fail hw s P Ms L d _ hk

end OrderO

/-! ### Paid programs -/

section GoodO

variable (parameter : PublicParameter) (data : PublicData) (w b0 : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot Lmax : ℕ) {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- A program whose final value is paid by the potential and the baseline payments. -/
def GoodO (L : QueryLog SigningSpec) (prog : OracleComp CostSpec HiddenBridge.Outcome) : Prop :=
  ∀ budget (s : State) (P : List Pair) (Ms : List Message) (d : Multiset View) (R : List Coordinate),
    Prepared initial s → PInv parameter data s P → MInv parameter data s Ms → DInv R d →
      CountInv parameter data Qtot s budget →
      ∑' out, Pr{let x ← interp tg initial model prog budget s}[x = out] * finalValue parameter data tg initial R out ≤
        potO parameter data w b0 Fail tg initial Lmax s P Ms L d budget +
          b0 * expectedFlagged tg initial model prog budget s

/-- The cover of a forgery only needs cached blocks, so it survives a growing cache. -/
theorem forsCover_mono (parameter : PublicParameter) (root : Digest) (outcome : HiddenBridge.Outcome)
    (reveals : List Coordinate) {cc cc' : QueryCache HashSpec} (hgrow : ∀ x v, cc x = some v → cc' x = some v)
    (hc : HiddenBridge.ForsCover parameter root outcome reveals cc) :
    HiddenBridge.ForsCover parameter root outcome reveals cc' := by
  obtain ⟨hvalid, digest, hdig, hrest⟩ := hc
  refine ⟨hvalid, digest, ?_, hrest⟩
  unfold HiddenBridge.cachedDigest at hdig ⊢
  cases hall : Completeness.allSome (α := fun _ => HashOutput) (fun call : DigestCall =>
      cc (messageDigestInput parameter root outcome.1.message outcome.1.signature.randomness call)) with
  | none => rw [hall] at hdig; cases hdig
  | some u =>
      rw [allSome_of_eq _ u fun call => hgrow _ _ (HiddenBridge.allSome_some hall call)]
      rw [hall] at hdig
      exact hdig

/-- **Leaf.** A FORS cover with no decided hit is paid by the potential. -/
theorem goodO_pure (hw : w ≤ 1) (L : QueryLog SigningSpec) (forgery : Forgery) (verified : Bool) :
    GoodO parameter data w b0 Fail Qtot Lmax tg initial model L (pure (forgery, L, verified)) := by
  intro budget s P Ms d R hprep hP hM hD hC
  rw [interp_pure, OracleComp.tsum_prEvent_pure_mul]
  refine le_trans ?_ le_self_add
  unfold finalValue
  simp only [Option.elim, List.append_nil]
  split_ifs with hcov
  swap
  · exact bot_le
  obtain ⟨⟨hvalid, digest, hdig, -, hunsigned, hcovered⟩, hreal⟩ := hcov
  set q : Pair := (forgery.message, forgery.signature.randomness) with hq
  unfold HiddenBridge.cachedDigest at hdig
  cases h0 : pcache parameter data q.1 s q.2 with
  | none =>
      have h0' : (Completeness.allSome (α := fun _ => HashOutput) fun call : DigestCall =>
          s.cache (messageDigestInput parameter data.root forgery.message forgery.signature.randomness
            call)) = none := h0
      rw [h0'] at hdig; cases hdig
  | some a =>
      have h0' : (Completeness.allSome (α := fun _ => HashOutput) fun call : DigestCall =>
          s.cache (messageDigestInput parameter data.root forgery.message forgery.signature.randomness
            call)) = some a := h0
      rw [h0'] at hdig
      have hdig' : truncateMessageDigest a = digest := by
        simpa using hdig
      subst hdig'
      have hlanded : LandedIn parameter data s q :=
        ⟨a firstCall, first_of_pcache parameter data h0, landed_full parameter _⟩
      have hqP := (hP.mem q).2 hlanded
      have hv : pview parameter data s q = Lifetime.localDigestView (truncateMessageDigest a) := by
        simp only [pview, h0, Option.elim, viewOf]
      unfold potO
      rw [ite_eq_right (by
        rintro (h | h)
        · exact hreal h
        · exact absurd hvalid (by simp [SigningTranscript.Valid]; omega))]
      refine le_trans ?_ le_self_add
      unfold coreO
      refine le_trans ?_ (le_trans (List.le_sum_of_mem (List.mem_map_of_mem hqP)) (le_self_add.trans le_self_add))
      unfold candO
      rw [ite_eq_left (show Unsigned L q from hunsigned)]
      split_ifs
      · exact le_rfl
      · unfold candValueO
        calc (1 : ℝ≥0∞) ≤ witnessFn (pview parameter data s q) d := by
              unfold witnessFn
              rw [hv]
              exact witness_pos_of_covered hD _ hcovered
          _ ≤ _ := base_le_termO hw (witness_props _) s Ms L _ d _ _

end GoodO

/-! ### Signing a message for the first time -/

section SignState

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) (Fail : Finset (Fin (2 ^ subtreeHeight))) (Qtot : ℕ)
  (m : Message)

variable {parameter data m}

theorem other_message_keptS (budget : ℕ) (s : State)
    (out : Run HashInput Coordinate (Option Signature) × State)
    (hout : out ∈ support (interp tg initial model (signCostSource parameter data m) budget s))
    (q : Pair) (hq : q.1 ≠ m) (call : DigestCall) :
    out.2.cache (pblk parameter data q call) = s.cache (pblk parameter data q call) := by
  refine interp_avoids_cache tg initial model _ _ (avoids_source parameter data m) budget s out hout _ ⟨?_, ?_⟩
  · exact msgInput_digestInput parameter data.root q.1 q.2 call
  · intro ρ call' h
    exact hq (congrArg Prod.fst
      (pblk_injective parameter data
        (show pblk parameter data q call = pblk parameter data (m, ρ) call' from h)).1)

/-- **The state after a signing call.** -/
theorem sign_paramsS (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hfail : ∀ ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (budget : ℕ) (s : State) (P : List Pair) (Ms : List Message) (d : Multiset View) (R : List Coordinate)
    (hprep : Prepared initial s) (hP : PInv parameter data s P) (hM : MInv parameter data s Ms) (hD : DInv R d)
    (hC : CountInv parameter data Qtot s budget)
    (out : Run HashInput Coordinate (Option Signature) × State)
    (hout : out ∈ support (interp tg initial model (signCostSource parameter data m) budget s))
    (r : Option Signature) (hr : out.1.1 = some r) :
    Prepared initial out.2 ∧ PInv parameter data out.2 (newPairs parameter data m s out.2 ++ P) ∧
      MInv parameter data out.2 (addMsg Ms m) ∧
      DInv (R ++ out.1.2.1) (discAfter parameter data m s d out) ∧
      CountInv parameter data Qtot out.2 (budget - traceCost out.1.2.2.1) ∧
      (∀ q ∈ P, pview parameter data out.2 q = pview parameter data s q) := by
  have hext := interp_extends tg initial model _ budget s out hout
  have hpinv : PairInv parameter data m out.2 :=
    source_pairInv tg initial model parameter data m (fun ρ call => hparse (m, ρ) call) budget s
      (pairInv_of_pinv hP m) out hout r hr
  have hpost := source_post tg initial model parameter data m (fun ρ call => hparse (m, ρ) call) Fail hfail
    budget s hprep out hout r hr
  have hother := other_message_keptS tg initial model budget s out hout
  have hgrow : ∀ (q : Pair) (call : DigestCall) (u : HashOutput),
      s.cache (pblk parameter data q call) = some u →
      out.2.cache (pblk parameter data q call) = some u := fun q call u h => hext.1 _ u h
  refine ⟨fun x v hx => hext.1 x v (hprep x v hx),
    ⟨?_, fun q => ?_, fun q hq call => ?_, fun q hq call => ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine List.nodup_append.2 ⟨newPairs_nodup parameter data m s out.2, hP.nodup, fun a ha b hb hab => ?_⟩
    subst hab
    obtain ⟨_, h0, _⟩ := (mem_newPairs parameter data m s).1 ha
    obtain ⟨u, hu, _⟩ := (hP.mem a).1 hb
    rw [h0] at hu; cases hu
  · rw [List.mem_append, mem_newPairs]
    constructor
    · rintro (⟨_, _, hl⟩ | hq)
      · exact hl
      · obtain ⟨u0, h0, hl⟩ := (hP.mem q).1 hq
        exact ⟨u0, hgrow q firstCall u0 h0, hl⟩
    · rintro ⟨u0, h0, hl⟩
      cases hs0 : s.cache (pblk parameter data q firstCall) with
      | none =>
          left
          refine ⟨?_, rfl, ⟨u0, h0, hl⟩⟩
          by_contra hm
          rw [hother q hm firstCall, hs0] at h0
          cases h0
      | some u =>
          right
          have := hgrow q firstCall u hs0
          rw [h0] at this
          cases this
          exact (hP.mem q).2 ⟨u0, hs0, hl⟩
  · -- a landed pair of `out.2` has every block
    obtain ⟨u0, h0, hl⟩ := hq
    by_cases hm : q.1 = m
    · obtain ⟨q1, q2⟩ := q
      simp only at hm
      subst hm
      exact Option.ne_none_iff_isSome.2 ((hpinv q2).2 u0 h0 hl call)
    · have hland : LandedIn parameter data s q := ⟨u0, by rw [← hother q hm firstCall]; exact h0, hl⟩
      rw [hother q hm call]
      exact hP.all q hland call
  · -- a pair of `out.2` without its index block has no block
    by_cases hm : q.1 = m
    · obtain ⟨q1, q2⟩ := q
      simp only at hm
      subst hm
      exact (hpinv q2).1 hq call
    · rw [hother q hm call]
      rw [hother q hm firstCall] at hq
      exact hP.first q hq call
  · refine ⟨addMsg_nodup hM.nodup _, fun m' ρ hne => ?_⟩
    by_cases hm' : m' = m
    · rw [hm']; exact mem_addMsg_self _ _
    · have hk : out.2.cache (blk parameter data m' ρ) = s.cache (blk parameter data m' ρ) :=
        hother (m', ρ) hm' firstCall
      rw [hk] at hne
      exact mem_addMsg_of_mem (hM.mem m' ρ hne)
  · -- every revealed FORS coordinate has a disclosed view
    intro i κ l q hmem
    rcases List.mem_append.1 hmem with hR | hrev
    · obtain ⟨v, hv, h1⟩ := hD i κ l q hR
      exact ⟨v, Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inl hv))), h1⟩
    · rcases hpost with ⟨_, hnil, _⟩ | ⟨ρs, u, hsel, hfors, hsig, hfl⟩
      · rw [hnil] at hrev; cases hrev
      · obtain ⟨hi, hleaf⟩ := hfors _ hrev i κ l q rfl
        refine ⟨viewOf u, ?_, by rw [hi]; rfl, by rw [hleaf]; rfl⟩
        have hv : pview parameter data out.2 (m, ρs) = viewOf u := pview_of_pcache (q := (m, ρs)) hsel.1
        rcases r with _ | sig
        · rw [(hfl rfl).1] at hrev; cases hrev
        · unfold discAfter
          rcases hsel.2.2.1 with hn | he
          · have hnew : (m, ρs) ∈ newPairs parameter data m s out.2 :=
              (mem_newPairs parameter data m s).2
                ⟨rfl, hn, ⟨u firstCall, cached_of_pcache (p := (m, ρs)) parameter data hsel.1 firstCall,
                  hsel.2.1⟩⟩
            refine Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inr ?_)))
            rw [Multiset.mem_coe, ← hv]
            exact List.mem_map_of_mem hnew
          · refine Multiset.mem_add.2 (Or.inr ?_)
            unfold poolDisc
            rw [hr]
            simp only [Option.elim]
            rw [hsig sig rfl, he, ite_eq_right (Option.some_ne_none _), hv]
            exact Multiset.mem_singleton_self _
  · intro m'
    have h1 : cachedCount parameter data m' out.2 ≤ cachedCount parameter data m' s + traceCost out.1.2.2.1 := by
      rw [cachedCount_eq, cachedCount_eq]
      exact interp_card_le tg initial model _ _ budget s out hout
    have h2 := interp_traceCost_le tg initial model _ budget s out hout
    have h3 := hC m'
    omega
  · intro q hq
    refine pview_congr parameter data fun call => ?_
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hP.all q ((hP.mem q).1 hq) call)
    rw [hv]
    exact hgrow q call v hv

end SignState

section SignUpperO

variable (parameter : PublicParameter) (data : PublicData) (w : ℝ≥0∞) (m : Message) (s : State) (n : ℕ)
  (d : Multiset View) (f : Multiset View → ℝ≥0∞)

/-- The live messages other than the signed one. -/
noncomputable def restMsgs (L : QueryLog SigningSpec) (Ms : List Message) : List Message :=
  (live L Ms).filter fun m' => decide (m' ≠ m)

/-- The value of a term through the groups of the other live messages. -/
noncomputable def restBase (rest : List Message) (excl : Pair → Prop) (J : List View) : Multiset View → ℝ≥0∞ :=
  grpAll parameter data s excl rest (virtualOnce Finset.univ w f n J)

/-- Upper value of one signing outcome, for the future pairs `J`. -/
noncomputable def upperO (rest : List Message) (excl : Pair → Prop)
    (out : Run HashInput Coordinate (Option Signature) × State) (J : List View) : ℝ≥0∞ :=
  restBase parameter data w s n f rest excl J d +
    (freshNewWeight parameter data m s
        (fun v => restBase parameter data w s n f rest excl J (d + {v}) - restBase parameter data w s n f rest excl J d) out +
      outWeight parameter data m s 0 (fun ρ v => if excl (m, ρ) then 0 else
        restBase parameter data w s n f rest excl J (d + {v}) - restBase parameter data w s n f rest excl J d) out)

variable {parameter data w m s n d f}

theorem msgLive_append {L : QueryLog SigningSpec} {r : Option Signature} {m' : Message} :
    MsgLive (L ++ [⟨m, r⟩]) m' ↔ MsgLive L m' ∧ m' ≠ m := by
  unfold MsgLive
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left _ he),
      fun hq => h ⟨m, r⟩ (List.mem_append_right _ (List.mem_singleton_self _)) hq.symm⟩
  · rintro ⟨h, hq⟩ e he
    rcases List.mem_append.1 he with he | he
    · exact h e he
    · rw [List.mem_singleton] at he
      subst he
      exact fun h' => hq h'.symm

/-- A signing request adds no live pair: its new pairs are of the signed message. -/
theorem livePairs_sign_length_le {L : QueryLog SigningSpec} {r : Option Signature} {P : List Pair}
    {s' : State} :
    (livePairs (L ++ [⟨m, r⟩]) (newPairs parameter data m s s' ++ P)).length ≤ (livePairs L P).length := by
  unfold livePairs
  rw [List.filter_append]
  have hnew : (newPairs parameter data m s s').filter
      (fun q => decide (MsgLive (L ++ [⟨m, r⟩]) q.1)) = [] := by
    refine List.filter_eq_nil_iff.2 fun q hq => ?_
    obtain ⟨hqm, _, _⟩ := (mem_newPairs parameter data m s).1 hq
    simp only [decide_eq_true_eq, msgLive_append, not_and, not_not]
    exact fun _ => hqm
  rw [hnew, List.nil_append]
  refine List.Sublist.length_le (List.monotone_filter_right _ fun q hq => ?_)
  simp only [decide_eq_true_eq, msgLive_append] at hq ⊢
  exact hq.1

/-- After signing, the live messages are the other live messages. -/
theorem live_after (L : QueryLog SigningSpec) (r : Option Signature) (Ms : List Message) :
    live (L ++ [⟨m, r⟩]) (addMsg Ms m) = restMsgs m L Ms := by
  have hfil : ∀ l : List Message, l.filter (fun m' => decide (MsgLive (L ++ [⟨m, r⟩]) m')) =
      (l.filter fun m' => decide (MsgLive L m')).filter fun m' => decide (m' ≠ m) := by
    intro l
    rw [List.filter_filter]
    refine List.filter_congr fun m' _ => ?_
    rw [Bool.eq_iff_iff]
    simp [msgLive_append, and_comm]
  unfold live restMsgs addMsg
  split_ifs with hm
  · exact hfil Ms
  · rw [List.filter_cons, ite_eq_right (by simp [msgLive_append]), hfil Ms]
    rfl

/-- Before signing a live message, the live messages are it and the others. -/
theorem live_perm {L : QueryLog SigningSpec} (hm : MsgLive L m) {Ms : List Message} (hMs : Ms.Nodup) :
    (live L (addMsg Ms m)).Perm (m :: restMsgs m L Ms) := by
  have hnd : (live L (addMsg Ms m)).Nodup := live_nodup L (addMsg_nodup hMs m)
  have hmem : m ∈ live L (addMsg Ms m) := mem_live.2 ⟨mem_addMsg_self _ _, hm⟩
  refine (List.perm_cons_erase hmem).trans (List.Perm.cons m (List.Perm.of_eq ?_))
  rw [hnd.erase_eq_filter]
  unfold restMsgs live addMsg
  split_ifs with h
  · refine List.filter_congr fun m' _ => ?_
    rw [Bool.eq_iff_iff]
    simp [bne_iff_ne]
  · rw [List.filter_cons, ite_eq_left (by simpa using hm), List.filter_cons, ite_eq_right (by simp)]
    refine List.filter_congr fun m' _ => ?_
    rw [Bool.eq_iff_iff]
    simp [bne_iff_ne]

/-- A term through the group of a live message and the groups of the others. -/
theorem termO_eq_cons {L : QueryLog SigningSpec} (hm : MsgLive L m) {Ms : List Message}
    (hM : MInv parameter data s Ms) (excl : Pair → Prop) (k : ℕ) :
    termO parameter data w s Ms L excl f d n k =
      creations Finset.univ landing (fun J => grpAll parameter data s excl (m :: restMsgs m L Ms)
        (virtualOnce Finset.univ w f n J) d) k [] := by
  rw [← termO_addMsg hM L excl m f d n k]
  unfold termO termBase
  congr 1
  funext J
  exact grpAll_perm s excl _ (live_perm hm hM.nodup) d

end SignUpperO

/-- The groups see the state only through the digest blocks of their messages. -/
theorem grpAll_blocksOn {parameter : PublicParameter} {data : PublicData} {s s' : State} (excl : Pair → Prop)
    (F : Multiset View → ℝ≥0∞) :
    ∀ (Ms : List Message), (∀ m ∈ Ms, ∀ ρ call,
        s'.cache (pblk parameter data (m, ρ) call) = s.cache (pblk parameter data (m, ρ) call)) →
      ∀ d, grpAll parameter data s' excl Ms F d = grpAll parameter data s excl Ms F d
  | [], _, _ => rfl
  | m :: Ms, h, d => by
      have hm := h m (List.mem_cons_self ..)
      have hst : stOf parameter data m s' = stOf parameter data m s := by
        funext ρ
        simp only [stOf]
        rw [show s'.cache (blk parameter data m ρ) = s.cache (blk parameter data m ρ) from hm ρ firstCall]
      have hext : extOf parameter data s' excl m = extOf parameter data s excl m := by
        funext ρ
        unfold extOf
        rw [pview_congr parameter data (hm ρ)]
      simp only [grpAll, grpM]
      rw [hst, hext]
      exact grp_congr _ _ (fun e => grpAll_blocksOn excl F Ms (fun m' hm' => h m' (List.mem_cons_of_mem _ hm')) e) d

section SignExpectO

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  {parameter : PublicParameter} {data : PublicData} {w : ℝ≥0∞} {m : Message} {s : State} {n : ℕ}
  {d : Multiset View} {f : Multiset View → ℝ≥0∞}

theorem virtualOnce_succ_nil (J : List View) (e : Multiset View) :
    virtualOnce Finset.univ w f (n + 1) J e = freshAvg Finset.univ fun v => virtualOnce Finset.univ w f n J (e + {v}) := by
  have h := virtualOnce_succ (U := (Finset.univ : Finset View)) (w := w) (f := f) n [] J e
  simpa [itemCoins, slotValue] using h

/-- **A dominated term.** Averaged over a signing call, the upper value of a term is at most its
value with one more fresh slot and the group of the signed message. -/
theorem term_expectO (hparse : ∀ ρ call, model.parse (GraphView.pblk parameter data m ρ call) = none)
    (hkind : ∀ ρ call, tg.kind (GraphView.pblk parameter data m ρ call) = .none) (hinv : PairInv parameter data m s)
    (hf : MonoFin f) (rest : List Message) (excl : Pair → Prop) (budget k : ℕ) :
    ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
        creations Finset.univ landing (fun J => upperO parameter data w m s n d f rest excl out J) k [] ≤
      creations Finset.univ landing (fun J => grpAll parameter data s excl (m :: rest)
        (virtualOnce Finset.univ w f (n + 1) J) d) k [] := by
  rw [creations_tsum]
  refine creations_mono (fun J => ?_) k []
  have hX : Monotone' (restBase parameter data w s n f rest excl J) :=
    grpAll_mono s excl (virtualOnce_mono hf.1 n J) rest
  refine le_trans (sign_term tg initial model parameter data m hparse hkind hX s hinv d excl budget) (le_of_eq ?_)
  simp only [grpAll]
  refine grp_congr _ _ (fun e => ?_) d
  unfold restBase
  symm
  rw [grpAll_congr s excl (virtualOnce_succ_nil J) rest e, grpAll_freshAvg]
  congr 1
  funext v
  exact grpAll_shift s excl _ {v} rest e

/-- The fresh pair completed by a signing call weighs at most its fresh average. -/
theorem fresh_expectO (hparse : ∀ ρ call, model.parse (GraphView.pblk parameter data m ρ call) = none)
    (hkind : ∀ ρ call, tg.kind (GraphView.pblk parameter data m ρ call) = .none)
    (hinv : PairInv parameter data m s) (gf : View → ℝ≥0∞) (budget : ℕ) :
    ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
        freshNewWeight parameter data m s gf out ≤ freshAvg Finset.univ gf := by
  unfold signCostSource
  rw [interp_liftProb_bind, OracleComp.tsum_prEvent_bind_mul]
  have hstart : ∀ start : Randomness, ∑' out, Pr{let x ← (interp tg initial model
      (signCostSourceLoop parameter data m (data.step m) digestAttemptLimit start) budget s)}[x = out] *
      freshNewWeight parameter data m s gf out ≤ freshAvg Finset.univ gf := by
    intro start
    have h := scan_bound_comb tg initial model parameter data m hparse hkind s hinv gf (fun _ _ => 0)
      digestAttemptLimit (by unfold digestAttemptLimit; norm_num) budget start
    refine le_trans (tsum_le_tsum fun out => mul_le_mul_right le_self_add _) (le_trans h ?_)
    refine walk_le landing_le_one _ (fun ρ => ?_) le_rfl bot_le _ start
    unfold poolValue
    cases pcache parameter data m s ρ <;> simp
  calc _ ≤ ∑' start, Pr{let x ← ($ᵗ Randomness : ProbComp Randomness)}[x = start] * freshAvg Finset.univ gf :=
        tsum_le_tsum fun start => mul_le_mul_right (hstart start) _
    _ ≤ _ := by rw [ENNReal.tsum_mul_right]; exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)

end SignExpectO

/-! ### The potential after signing a message for the first time -/

section SignPointO

variable (parameter : PublicParameter) (data : PublicData) (w b0 : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (m : Message) (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View)

/-- Bound for one outcome of a signing call. -/
noncomputable def canonO (n k : ℕ) (out : Run HashInput Coordinate (Option Signature) × State) : ℝ≥0∞ :=
  freshNewWeight parameter data m s (fun v => if v.1 ∈ Fail then 1 else 0) out +
  (P.map fun q => if Unsigned L q then (if (pview parameter data s q).1 ∈ Fail then 1 else
      creations Finset.univ landing (fun J => upperO parameter data w m s n d (witnessFn (pview parameter data s q))
        (restMsgs m L Ms) (· = q) out J) k []) else 0).sum +
  k * (creations Finset.univ landing (fun J => upperO parameter data w m s n d (excess b0)
      (restMsgs m L Ms) (fun _ => False) out J) k [] + failMass Fail) +
  n * failMass Fail

variable {parameter data w b0 Fail m s P Ms L d}

theorem freshNewWeight_ge {out : Run HashInput Coordinate (Option Signature) × State} {r : Option Signature}
    (hres : out.1.1 = some r) {ρ : Randomness} {u : DigestCall → HashOutput}
    (hs0 : s.cache (blk parameter data m ρ) = none) (h0 : pcache parameter data m out.2 ρ = some u)
    (hl : Landed parameter (blockIndex (u firstCall))) (g : View → ℝ≥0∞) :
    g (viewOf u) ≤ freshNewWeight parameter data m s g out := by
  unfold freshNewWeight
  rw [ite_eq_left (by rw [hres]; rfl)]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun ρ' => if s.cache (blk parameter data m ρ') = none then
    (pcache parameter data m out.2 ρ').elim 0 (fun w =>
      if Landed parameter (blockIndex (w firstCall)) then g (viewOf w) else 0) else 0)
    (fun _ _ => bot_le) (Finset.mem_univ ρ))
  simp only [hs0, h0, Option.elim, ite_true, ite_eq_left hl]

end SignPointO

section SignPointMainO

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) (w b0 : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot : ℕ) (m : Message)

/-- A term after one signing outcome is below its upper value. -/
theorem post_term_leO (hw : w ≤ 1) {f : Multiset View → ℝ≥0∞} (hf : MonoFin f)
    (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hfail : ∀ ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (budget : ℕ) (s : State) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View)
    (hprep : Prepared initial s)
    (out : Run HashInput Coordinate (Option Signature) × State)
    (hout : out ∈ support (interp tg initial model (signCostSource parameter data m) budget s))
    (r : Option Signature) (hr : out.1.1 = some r) (excl : Pair → Prop)
    (hex : ∀ sig, r = some sig → s.cache (blk parameter data m sig.randomness) ≠ none → ¬excl (m, sig.randomness))
    (n : ℕ) {k' k : ℕ} (hk : k' ≤ k) :
    termO parameter data w out.2 (addMsg Ms m) (L ++ [⟨m, r⟩]) excl f (discAfter parameter data m s d out) n k' ≤
      creations Finset.univ landing (fun J => upperO parameter data w m s n d f (restMsgs m L Ms) excl out J) k [] := by
  have hpost := source_post tg initial model parameter data m (fun ρ call => hparse (m, ρ) call) Fail hfail
    budget s hprep out hout r hr
  have hshape := sign_shape parameter data Fail m hpost out rfl hr
  refine le_trans (termO_mono hw hf _ _ _ excl _ n hk) (creations_mono (fun J => ?_) k [])
  unfold termBase
  rw [live_after L r Ms]
  have hsame : grpAll parameter data out.2 excl (restMsgs m L Ms) (virtualOnce Finset.univ w f n J)
      (discAfter parameter data m s d out) =
      grpAll parameter data s excl (restMsgs m L Ms) (virtualOnce Finset.univ w f n J)
        (discAfter parameter data m s d out) := by
    refine grpAll_blocksOn excl _ _ (fun m' hm' ρ call => ?_) _
    have hne : m' ≠ m := by
      unfold restMsgs at hm'
      simpa using (List.mem_filter.1 hm').2
    exact other_message_keptS tg initial model budget s out hout (m', ρ) hne call
  rw [hsame]
  exact upper_pointX (grpAll_mono s excl (virtualOnce_mono hf.1 n J) _) d excl out r hr Fail hshape hex

/-- **The potential after one signing outcome**, the signer's interpreter budget `bi` apart from the
potential's budget `budget`. -/
theorem sign_pointO2 (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hfail : ∀ ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hw : w ≤ 1) (bi budget : ℕ) (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec)
    (d : Multiset View) (R : List Coordinate) (hprep : Prepared initial s) (hP : PInv parameter data s P)
    (hM : MInv parameter data s Ms) (hD : DInv R d) (hC : CountInv parameter data Qtot s bi)
    (out : Run HashInput Coordinate (Option Signature) × State)
    (hout : out ∈ support (interp tg initial model (signCostSource parameter data m) bi s))
    (r : Option Signature) (hr : out.1.1 = some r) {k' : ℕ} (hk : k' ≤ budget) :
    (if Realized tg initial out.2 ∨ signatureLimit < (L ++ [⟨m, r⟩] : QueryLog SigningSpec).length then 0
      else coreO parameter data w b0 Fail out.2 (newPairs parameter data m s out.2 ++ P) (addMsg Ms m)
        (L ++ [⟨m, r⟩]) (discAfter parameter data m s d out)
        (signatureLimit - (L ++ [⟨m, r⟩] : QueryLog SigningSpec).length) k') ≤
      if Realized tg initial s ∨ signatureLimit ≤ L.length then 0
      else canonO parameter data w b0 Fail m s P Ms L d (signatureLimit - (L.length + 1)) budget out := by
  obtain ⟨_, hP', _, _, _, hview⟩ := sign_paramsS tg initial model Fail Qtot hparse hfail bi
    s P Ms d R hprep hP hM hD hC out hout r hr
  have hext := interp_extends tg initial model _ bi s out hout
  have hpost := source_post tg initial model parameter data m (fun ρ call => hparse (m, ρ) call) Fail hfail
    bi s hprep out hout r hr
  have hshape := sign_shape parameter data Fail m hpost out rfl hr
  by_cases hcase : Realized tg initial out.2 ∨ signatureLimit < (L ++ [⟨m, r⟩] : QueryLog SigningSpec).length
  · rw [ite_eq_left hcase]; exact bot_le
  rw [ite_eq_right hcase]
  have hreal : ¬Realized tg initial s := fun h => hcase (Or.inl (realized_of_extends tg initial hext h))
  have hlen : L.length < signatureLimit := by
    have := hcase
    simp only [List.length_append, List.length_singleton, not_or, not_lt] at this
    omega
  rw [ite_eq_right (by push Not; exact ⟨hreal, hlen⟩)]
  have hn : signatureLimit - (L ++ [⟨m, r⟩] : QueryLog SigningSpec).length = signatureLimit - (L.length + 1) := by simp
  rw [hn]
  set n := signatureLimit - (L.length + 1) with hndef
  unfold coreO canonO
  rw [List.map_append, List.sum_append]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
  · -- new pairs: only a failed fresh pair stays a candidate
    rcases hshape with ⟨hnew, _⟩ | ⟨ρ, u, hnew, _, h0, hl, hs0, _, hfl, hsig⟩ | ⟨_, _, _, hnew, _⟩
    · unfold newPairs; rw [hnew]; simp
    · have hv : pview parameter data out.2 (m, ρ) = viewOf u := pview_of_pcache (q := (m, ρ)) h0
      have hlist : newPairs parameter data m s out.2 = [(m, ρ)] := by
        unfold newPairs; rw [hnew, Finset.toList_singleton]; rfl
      rw [hlist]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      refine le_trans ?_ (freshNewWeight_ge hr hs0 h0 hl (fun v => if v.1 ∈ Fail then 1 else 0))
      unfold candO
      rw [hv]
      split_ifs with hu hF hF'
      · exact le_rfl
      · exfalso
        rcases r with _ | sig
        · exact hF (hfl rfl)
        · exact not_unsigned_signed (m := m) (L := L) (sig := sig) (by rw [hsig sig rfl]; exact hu)
      · exact bot_le
      · exact le_rfl
    · unfold newPairs; rw [hnew]; simp
  · -- old candidates
    refine List.sum_le_sum fun q hq => ?_
    unfold candO
    by_cases hU' : Unsigned (L ++ [⟨m, r⟩] : QueryLog SigningSpec) q
    · have hU := unsigned_of_append hU'
      rw [ite_eq_left hU', ite_eq_left hU, hview q hq]
      split_ifs with hF
      · exact le_rfl
      · unfold candValueO
        rw [hview q hq]
        refine post_term_leO tg initial model parameter data w Fail m hw (witness_props _) hparse hfail bi s Ms L d
          hprep out hout r hr (· = q) (fun sig hsig _ heq => ?_) n hk
        subst hsig
        exact not_unsigned_signed (m := m) (L := L) (by rw [heq]; exact hU')
    · rw [ite_eq_right hU']
      exact bot_le
  · -- the excess forecast
    refine mul_le_mul' (by exact_mod_cast hk) (add_le_add ?_ le_rfl)
    unfold hValueO
    exact post_term_leO tg initial model parameter data w Fail m hw (excess_props b0) hparse hfail bi s Ms L d
      hprep out hout r hr (fun _ => False) (fun _ _ _ h => h) n hk

/-- **The signing step in expectation**, for a message signed for the first time, the signer's
interpreter budget `bi` apart from the potential's budget `budget`. -/
theorem sign_expectO2 (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (bi budget : ℕ) (s : State) (P : List Pair) (Ms : List Message)
    (L : QueryLog SigningSpec) (hm : MsgLive L m) (d : Multiset View) (hM : MInv parameter data s Ms)
    (hinv : PairInv parameter data m s) :
    ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) bi s}[x = out] *
        (if Realized tg initial s ∨ signatureLimit ≤ L.length then 0
          else canonO parameter data w b0 Fail m s P Ms L d (signatureLimit - (L.length + 1)) budget out) ≤
      if Realized tg initial s ∨ signatureLimit < L.length then 0
      else coreO parameter data w b0 Fail s P Ms L d (signatureLimit - L.length) budget := by
  by_cases hcase : Realized tg initial s ∨ signatureLimit ≤ L.length
  · simp only [ite_eq_left hcase, mul_zero, tsum_zero]
    exact bot_le
  simp only [ite_eq_right hcase]
  have hcase' : ¬Realized tg initial s ∧ L.length < signatureLimit := by push Not at hcase; exact hcase
  have hlen := hcase'.2
  rw [ite_eq_right (by rintro (h | h); exact hcase'.1 h; omega)]
  set n := signatureLimit - (L.length + 1) with hn
  have hn1 : signatureLimit - L.length = n + 1 := by omega
  rw [hn1]
  have hparse' : ∀ ρ call, model.parse (GraphView.pblk parameter data m ρ call) = none :=
    fun ρ call => hparse (m, ρ) call
  have hkind' : ∀ ρ call, tg.kind (GraphView.pblk parameter data m ρ call) = .none :=
    fun ρ call => hkind (m, ρ) call
  have hmass : ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) bi s}[x = out] ≤ 1 :=
    (OracleComp.tsum_prEvent_le_one _)
  have hFN : ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) bi s}[x = out] *
      freshNewWeight parameter data m s (fun v => if v.1 ∈ Fail then 1 else 0) out ≤ failMass Fail :=
    fresh_expectO tg initial model hparse' hkind' hinv _ bi
  have hT : ∀ q ∈ P, ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) bi s}[x = out] *
      (if Unsigned L q then (if (pview parameter data s q).1 ∈ Fail then 1 else
        creations Finset.univ landing (fun J => upperO parameter data w m s n d (witnessFn (pview parameter data s q))
          (restMsgs m L Ms) (· = q) out J) budget []) else 0) ≤
      candO parameter data w Fail s Ms L d (n + 1) budget q := by
    intro q _
    unfold candO
    split_ifs
    · rw [ENNReal.tsum_mul_right, mul_one]; exact hmass
    · unfold candValueO
      rw [termO_eq_cons hm hM]
      exact term_expectO tg initial model hparse' hkind' hinv (witness_props _) _ _ bi budget
    · simp
  have hH : ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) bi s}[x = out] *
      creations Finset.univ landing (fun J => upperO parameter data w m s n d (excess b0)
        (restMsgs m L Ms) (fun _ => False) out J) budget [] ≤ hValueO parameter data w b0 s Ms L d (n + 1) budget := by
    unfold hValueO
    rw [termO_eq_cons hm hM]
    exact term_expectO tg initial model hparse' hkind' hinv (excess_props b0) _ _ bi budget
  unfold canonO coreO
  simp only [mul_add, tsum_add]
  rw [tsum_list_sum]
  calc _ ≤ failMass Fail + (P.map (candO parameter data w Fail s Ms L d (n + 1) budget)).sum +
        (budget * hValueO parameter data w b0 s Ms L d (n + 1) budget + budget * failMass Fail) +
          n * failMass Fail := by
        refine add_le_add (add_le_add (add_le_add hFN (List.sum_le_sum hT)) (add_le_add ?_ ?_)) ?_
        · simp only [mul_left_comm _ (budget : ℝ≥0∞), ENNReal.tsum_mul_left]
          exact mul_le_mul_right hH _
        · rw [ENNReal.tsum_mul_right]; exact mul_le_of_le_one_left' hmass
        · rw [ENNReal.tsum_mul_right]; exact mul_le_of_le_one_left' hmass
    _ = _ := by push_cast; ring

end SignPointMainO

end FORS.Security.ForsPotential
end

end

-- FORS/CoverPotential/FairCoin.lean
section

@[expose] public section

/-! The fair share `wbarOf q` of the grinding signer at budget `q`, its fair-share hypotheses, real
forms of the landing probability, and the final real inequality behind
`(1 - budget 0 q) + q H(q) + (q + K + N) 2^-200 ≤ (q + K) / 2^127`. -/

open ENNReal

namespace FORS.Security.H0

variable [Params]

open Concrete ForsPrice ForsPotential

/-- The inverse of the landing probability. -/
def scanM : ℕ := 2 ^ (totalHeight - subtreeHeight)

/-- The cap on the cached landed pairs of unsigned messages at budget `q`: `65 ⌈q / (64 M)⌉ + 2^15`. -/
def LmaxOf (q : ℕ) : ℕ := 65 * ((q + 64 * scanM - 1) / (64 * scanM)) + 2 ^ 15

/-- The mass that the group of a message keeps on the identity, times `2^128`, at budget `q`. -/
def denOf (q : ℕ) : ℕ := 2 ^ 128 - (q + 2 ^ 32 + (scanM - 1) * LmaxOf q)

/-- Coin probability of the scan signer at budget `q` (with `Cmax = q + 2^32`, `Lmax = LmaxOf q`):
`(2 M − 1) / denOf q`, so that `landing · wbarOf q = (2 − landing) / denOf q`. -/
noncomputable def wbarOf (q : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((2 * (scanM : ℝ) - 1) / (denOf q : ℝ))

theorem landing_eq : landing = ENNReal.ofReal (1 / 2 ^ (totalHeight - subtreeHeight)) := by
  unfold landing
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  rw [← ENNReal.ofReal_natCast]
  congr 1
  push_cast
  rfl

theorem scanM_pos : 0 < scanM := Nat.two_pow_pos _

theorem landing_eq_M : landing = ENNReal.ofReal (1 / (scanM : ℝ)) := by
  rw [landing_eq]
  congr 2
  unfold scanM
  push_cast
  rfl

/-! ### The fair-rate hypotheses -/

/-- **The coin of the scan signer is fair** at every budget whose identity mass pays it. -/
theorem fair_of (q : ℕ) (hq : q + 2 ^ 32 + (scanM - 1) * LmaxOf q + (2 * scanM - 1) ≤ 2 ^ 128) :
    FairS (wbarOf q) (q + 2 ^ 32) (LmaxOf q) := by
  have hM : (1 : ℝ) ≤ (scanM : ℝ) := by exact_mod_cast scanM_pos
  have hD : denOf q + (q + 2 ^ 32 + (scanM - 1) * LmaxOf q) = 2 ^ 128 := by unfold denOf; omega
  have hDge : 2 * scanM - 1 ≤ denOf q := by unfold denOf; omega
  have hDpos : (0 : ℝ) < (denOf q : ℝ) := by
    have : 0 < denOf q := by have := scanM_pos; omega
    exact_mod_cast this
  have hDr : (denOf q : ℝ) = 2 ^ 128 - ((q : ℝ) + 2 ^ 32 + ((scanM : ℝ) - 1) * (LmaxOf q : ℝ)) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hD
    push_cast [Nat.cast_sub scanM_pos] at h
    linarith
  have hDger : 2 * (scanM : ℝ) - 1 ≤ (denOf q : ℝ) := by
    have h : ((2 * scanM - 1 : ℕ) : ℝ) ≤ (denOf q : ℝ) := by exact_mod_cast hDge
    have h2 : ((2 * scanM - 1 : ℕ) : ℝ) = 2 * (scanM : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := scanM_pos; omega)]; push_cast; ring
    linarith
  refine ⟨?_, ?_⟩
  · unfold wbarOf
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((div_le_one hDpos).2 hDger)
  · have hc : (Fintype.card Randomness : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 ^ 128) := by
      rw [GraphView.card_randomness, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
      congr 1
      rw [← ENNReal.ofReal_natCast]
      congr 1
      norm_num
    have hl1 : (1 : ℝ≥0∞) - landing = ENNReal.ofReal (1 - 1 / (scanM : ℝ)) := by
      rw [landing_eq_M, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    have hnat : ∀ n : ℕ, (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := fun n => (ENNReal.ofReal_natCast n).symm
    have h1M : (0 : ℝ) ≤ 1 - 1 / (scanM : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]; exact hM
    rw [hc, hl1, landing_eq_M, hnat (q + 2 ^ 32), hnat (LmaxOf q)]
    unfold wbarOf
    have hsub : (0 : ℝ) ≤ 1 / (scanM : ℝ) * (((q + 2 ^ 32 : ℕ) : ℝ) * (1 / 2 ^ 128)) +
        (LmaxOf q : ℝ) * (1 - 1 / (scanM : ℝ)) * (1 / 2 ^ 128) := by positivity
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add h1M (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_sub _ hsub, ← ENNReal.ofReal_mul (by
        apply div_nonneg _ hDpos.le; linarith)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hM0 : (scanM : ℝ) ≠ 0 := by linarith
    push_cast
    rw [hDr] at hDpos ⊢
    field_simp
    ring

theorem wbar_le_one (q : ℕ) (hq : q + 2 ^ 32 + (scanM - 1) * LmaxOf q + (2 * scanM - 1) ≤ 2 ^ 128) :
    wbarOf q ≤ 1 := (fair_of q hq).le_one

/-- The creation rate of the scan signer: `landing · wbarOf q = (2 − landing) / denOf q`. -/
theorem landing_mul_wbar (q : ℕ) (hq : q + 2 ^ 32 + (scanM - 1) * LmaxOf q + (2 * scanM - 1) ≤ 2 ^ 128) :
    (landing * wbarOf q).toReal = (2 - 1 / (scanM : ℝ)) / (denOf q : ℝ) := by
  have hM : (1 : ℝ) ≤ (scanM : ℝ) := by exact_mod_cast scanM_pos
  have hDpos : (0 : ℝ) < (denOf q : ℝ) := by
    have : 0 < denOf q := by unfold denOf; have := scanM_pos; omega
    exact_mod_cast this
  unfold wbarOf
  rw [landing_eq_M, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by
    apply mul_nonneg (by positivity); apply div_nonneg _ hDpos.le; linarith)]
  have hM0 : (scanM : ℝ) ≠ 0 := by linarith
  field_simp

/-! ### Monotonicity in the budget -/

theorem LmaxOf_mono {q q' : ℕ} (h : q ≤ q') : LmaxOf q ≤ LmaxOf q' := by
  unfold LmaxOf
  have : (q + 64 * scanM - 1) / (64 * scanM) ≤ (q' + 64 * scanM - 1) / (64 * scanM) :=
    Nat.div_le_div_right (by omega)
  omega

/-- The fair-rate condition of a budget holds at every smaller budget. -/
theorem fair_cond_mono {q q' : ℕ} (h : q ≤ q')
    (hq' : q' + 2 ^ 32 + (scanM - 1) * LmaxOf q' + (2 * scanM - 1) ≤ 2 ^ 128) :
    q + 2 ^ 32 + (scanM - 1) * LmaxOf q + (2 * scanM - 1) ≤ 2 ^ 128 := by
  have := Nat.mul_le_mul_left (scanM - 1) (LmaxOf_mono h)
  omega

theorem denOf_anti {q q' : ℕ} (h : q ≤ q') : denOf q' ≤ denOf q := by
  have := Nat.mul_le_mul_left (scanM - 1) (LmaxOf_mono h)
  unfold denOf
  omega

/-! ### The cap term at the start -/

theorem pow_le_cap (n : ℕ) (hn : 0 < n) : (1 + 1 / (n : ℝ)) ^ n ≤ (65 / 64 : ℝ) ^ 65 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
    have := Real.add_one_le_exp (1 / (n : ℝ)); linarith
  have h2 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
    calc (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp (1 / (n : ℝ)) ^ n := pow_le_pow_left₀ (by positivity) h1 n
      _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
  have h3 : Real.exp 1 ≤ (65 / 64 : ℝ) ^ 65 := by
    refine le_trans Real.exp_one_lt_d9.le ?_
    norm_num
  exact h2.trans h3

/-- **The cap term at the start is negligible**: `lam (LmaxOf q) 0 q ≤ (64/65)^(2^15)`. -/
theorem lam_start (q : ℕ) : lam (LmaxOf q) 0 q ≤ ENNReal.ofReal ((64 / 65 : ℝ) ^ (2 ^ 15 : ℕ)) := by
  have hM : (1 : ℝ) ≤ (scanM : ℝ) := by exact_mod_cast scanM_pos
  set n := 64 * scanM with hn
  have hn0 : 0 < n := by have := scanM_pos; omega
  set A := (q + n - 1) / n with hA
  have hqA : q ≤ n * A := by
    have h1 := Nat.div_add_mod (q + n - 1) n
    have h2 := Nat.mod_lt (q + n - 1) hn0
    rw [← hA] at h1
    omega
  have hx : (1 : ℝ) ≤ 1 + 1 / (n : ℝ) := by
    have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith
  have hreal : (1 + 1 / (n : ℝ)) ^ q * (64 / 65 : ℝ) ^ (65 * A + 2 ^ 15) ≤ (64 / 65 : ℝ) ^ (2 ^ 15 : ℕ) := by
    have h1 : (1 + 1 / (n : ℝ)) ^ q ≤ ((65 / 64 : ℝ) ^ 65) ^ A := by
      calc (1 + 1 / (n : ℝ)) ^ q ≤ (1 + 1 / (n : ℝ)) ^ (n * A) := pow_le_pow_right₀ hx hqA
        _ = ((1 + 1 / (n : ℝ)) ^ n) ^ A := pow_mul _ _ _
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (pow_le_cap n hn0) A
    calc (1 + 1 / (n : ℝ)) ^ q * (64 / 65 : ℝ) ^ (65 * A + 2 ^ 15)
        ≤ ((65 / 64 : ℝ) ^ 65) ^ A * (64 / 65 : ℝ) ^ (65 * A + 2 ^ 15) := by gcongr
      _ = ((65 / 64 : ℝ) * (64 / 65)) ^ (65 * A) * (64 / 65 : ℝ) ^ (2 ^ 15 : ℕ) := by
          rw [← pow_mul, pow_add, mul_pow, mul_assoc]
      _ = _ := by norm_num
  have hland : (1 : ℝ≥0∞) + landing / 64 = ENNReal.ofReal (1 + 1 / (n : ℝ)) := by
    rw [landing_eq_M, ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one]
    congr 1
    rw [show (64 : ℝ≥0∞) = ENNReal.ofReal 64 by norm_num, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    congr 1
    rw [hn]
    push_cast
    field_simp
  have h64 : ((64 : ℝ≥0∞) / 65) = ENNReal.ofReal (64 / 65) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  unfold lam LmaxOf
  rw [pow_zero, one_mul, hland, h64, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The final real inequality. -/
theorem final_real (q qa qb Kc Nn Ar Le Y : ℝ) (hqa : qa ≤ q) (hqb : q ≤ qb) (hqa0 : 0 ≤ qa)
    (hAr : 0 ≤ Ar) (hLe0 : 0 ≤ Le) (hLe1 : Le < 1) (hY : Y ≤ Le / (1 - Le))
    (hcheck : qb * Ar * (Le / (1 - Le)) + (qb + Kc + Nn) / 2 ^ 200 ≤ (qa / 2 ^ 128) ^ 2 + Kc / 2 ^ 127) :
    (1 - ((2 ^ 128 - 0 - q) / (2 ^ 128 - 0)) ^ 2) + q * (Ar * Y) + (q + Kc + Nn) / 2 ^ 200 ≤
      (q + Kc) / 2 ^ 127 := by
  have hq0 : 0 ≤ q := le_trans hqa0 hqa
  have hF : 0 ≤ Le / (1 - Le) := div_nonneg hLe0 (by linarith)
  have h1 : q * (Ar * Y) ≤ qb * Ar * (Le / (1 - Le)) := by
    calc q * (Ar * Y) ≤ q * (Ar * (Le / (1 - Le))) := by gcongr
      _ ≤ qb * (Ar * (Le / (1 - Le))) := by gcongr
      _ = qb * Ar * (Le / (1 - Le)) := by ring
  have h2 : (qa / 2 ^ 128) ^ 2 ≤ (q / 2 ^ 128) ^ 2 := by gcongr
  have h3 : (q + Kc + Nn) / 2 ^ 200 ≤ (qb + Kc + Nn) / 2 ^ 200 := by gcongr
  have h4 : (1 - ((2 ^ 128 - 0 - q) / (2 ^ 128 - 0)) ^ 2) = 2 * q / 2 ^ 128 - (q / 2 ^ 128) ^ 2 := by
    simp only [sub_zero]
    field_simp
    ring
  have h5 : (q + Kc) / 2 ^ 127 = 2 * q / 2 ^ 128 + Kc / 2 ^ 127 := by
    field_simp
  rw [h4, h5]
  linarith

end FORS.Security.H0
end

end

-- FORS/CoverPotential/GenericWitness.lean
section

@[expose] public section

/-! The one-coin FORS potential of the scan signer with a generic monotone witness. A witness `W`
assigns to a target view and a multiset of disclosed views a monotone, finite value; the fresh-digest
price is `landing` times its average over a uniform target. The potential and its new-pair, order and
signing lemmas are those of `CoverPotential/OneCoin` (terms through `termO`, lists of touched
messages with `MInv`) with the cover witness replaced by `W` and an arbitrary monotone gate in place
of the decided-hit test, and without the cap term `lam`; the forecast level of the signing lemmas is
free of the run's budget. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.ForsPotential

variable [Params]

open FORS.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner FORS.Base.Domination

attribute [local instance] Classical.propDecidable

/-! ### Witnesses and their prices -/

/-- Monotone finite witnesses. -/
def WitnessProps (W : View → Multiset View → ℝ≥0∞) : Prop := ∀ v, MonoFin (W v)

/-- The fresh-digest price of a witness. -/
noncomputable def priceW (W : View → Multiset View → ℝ≥0∞) (D : Multiset View) : ℝ≥0∞ :=
  landing * freshAvg Finset.univ fun v => W v D

/-- The excess of the price over a baseline. -/
noncomputable def excessW (W : View → Multiset View → ℝ≥0∞) (b0 : ℝ≥0∞) (D : Multiset View) : ℝ≥0∞ :=
  priceW W D - b0

theorem priceW_props {W : View → Multiset View → ℝ≥0∞} (hW : WitnessProps W) : MonoFin (priceW W) := by
  refine ⟨fun a b hab => ?_, fun D => ?_⟩
  · unfold priceW
    exact mul_le_mul_right (freshAvg_mono _ fun v _ => (hW v).1 a b hab) _
  · unfold priceW
    refine ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top landing_le_one) ?_
    exact freshAvg_ne_top Finset.univ_nonempty fun v => (hW v).2 D

theorem excessW_props {W : View → Multiset View → ℝ≥0∞} (hW : WitnessProps W) {b0 : ℝ≥0∞} (_hb0 : b0 ≠ ⊤) :
    MonoFin (excessW W b0) := by
  refine ⟨fun a b hab => tsub_le_tsub_right ((priceW_props hW).1 a b hab) b0, fun D => ?_⟩
  unfold excessW
  exact ne_top_of_le_ne_top ((priceW_props hW).2 D) tsub_le_self

/-! ### The potential -/

section DefsG

variable (parameter : PublicParameter) (data : PublicData) (W : View → Multiset View → ℝ≥0∞)
  (wbar b0 : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))

/-- The forecast of a candidate: its own pair discloses nothing for it. -/
noncomputable def candValueG (s : State) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View)
    (n k : ℕ) (p : Pair) : ℝ≥0∞ :=
  termO parameter data wbar s Ms L (· = p) (W (pview parameter data s p)) d n k

/-- The excess forecast of a new pair. -/
noncomputable def hValueG (s : State) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View) (n k : ℕ) :
    ℝ≥0∞ :=
  termO parameter data wbar s Ms L (fun _ => False) (excessW W b0) d n k

/-- The value of a candidate: one at a failing index, its forecast otherwise; zero once signed. -/
noncomputable def candG (s : State) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View) (n k : ℕ)
    (p : Pair) : ℝ≥0∞ :=
  if Unsigned L p then
    (if (pview parameter data s p).1 ∈ Fail then 1 else candValueG parameter data W wbar s Ms L d n k p)
  else 0

/-- The potential without the gate. -/
noncomputable def coreG (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec)
    (d : Multiset View) (n k : ℕ) : ℝ≥0∞ :=
  (P.map (candG parameter data W wbar Fail s Ms L d n k)).sum +
    k * (hValueG parameter data W wbar b0 s Ms L d n k + failMass Fail) + n * failMass Fail

variable (gate : State → Prop)

/-- **The generic potential.** -/
noncomputable def potG (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec)
    (d : Multiset View) (k : ℕ) : ℝ≥0∞ :=
  if gate s ∨ signatureLimit < L.length then 0
  else coreG parameter data W wbar b0 Fail s P Ms L d (signatureLimit - L.length) k

end DefsG

section Basic

variable {parameter : PublicParameter} {data : PublicData} {W : View → Multiset View → ℝ≥0∞} (wbar b0 : ℝ≥0∞)

/-- A new candidate's forecast is at most the baseline plus one excess. -/
theorem fresh_forecastG (hw : wbar ≤ 1) (s : State) (Ms : List Message) (L : QueryLog SigningSpec)
    (excl : Pair → Prop) (d : Multiset View) (n k : ℕ) :
    landing * freshAvg Finset.univ (fun v => termO parameter data wbar s Ms L excl (W v) d n k) ≤
      b0 + termO parameter data wbar s Ms L excl (excessW W b0) d n k := by
  have hU : (Finset.univ : Finset View).Nonempty := Finset.univ_nonempty
  unfold termO
  rw [← creations_freshAvg, ← creations_const_mul]
  have hpt : ∀ J, landing * freshAvg Finset.univ (fun v => termBase parameter data wbar s Ms L excl (W v) d n J) ≤
      b0 + termBase parameter data wbar s Ms L excl (excessW W b0) d n J := by
    intro J
    unfold termBase
    rw [← grpAll_freshAvg, ← grpAll_const_mul]
    calc grpAll parameter data s excl (live L Ms)
          (fun e => landing * freshAvg Finset.univ fun v => virtualOnce Finset.univ wbar (W v) n J e) d
        ≤ grpAll parameter data s excl (live L Ms)
          (fun e => b0 + virtualOnce Finset.univ wbar (excessW W b0) n J e) d := by
          refine grpAll_le_of_le s excl (fun e => ?_) _ d
          rw [← virtualOnce_freshAvg hU, ← virtualOnce_const_mul]
          calc virtualOnce Finset.univ wbar (fun D => landing * freshAvg Finset.univ fun v => W v D) n J e
              ≤ virtualOnce Finset.univ wbar (fun D => b0 + excessW W b0 D) n J e :=
                virtualOnce_mono_base (fun D => show priceW W D ≤ b0 + (priceW W D - b0) from le_add_tsub) n J e
            _ = b0 + virtualOnce Finset.univ wbar (excessW W b0) n J e := by
                rw [virtualOnce_add hU (fun _ => b0) (excessW W b0), virtualOnce_const hU hw]
      _ = _ := by
          rw [grpAll_add s excl (fun _ => b0), grpAll_const]
  calc creations Finset.univ landing (fun J => landing * freshAvg Finset.univ fun v =>
        termBase parameter data wbar s Ms L excl (W v) d n J) k []
      ≤ creations Finset.univ landing (fun J => b0 + termBase parameter data wbar s Ms L excl (excessW W b0) d n J) k [] :=
        creations_mono hpt k []
    _ = _ := by rw [creations_add (fun _ => b0), creations_const Finset.univ_nonempty landing_le_one]

/-- The witness of a candidate is below its forecast. -/
theorem base_le_candValueG (hW : WitnessProps W) (hw : wbar ≤ 1) (s : State) (Ms : List Message)
    (L : QueryLog SigningSpec) (d : Multiset View) (n k : ℕ) (p : Pair) :
    W (pview parameter data s p) d ≤ candValueG parameter data W wbar s Ms L d n k p :=
  base_le_termO hw (hW _) s Ms L _ d n k

end Basic

/-! ### A new pair -/

section NewPairG

variable {parameter : PublicParameter} {data : PublicData} {W : View → Multiset View → ℝ≥0∞} (wbar b0 : ℝ≥0∞)
  (Fail : Finset (Fin (2 ^ subtreeHeight)))

theorem candValueG_mono (hW : WitnessProps W) (hw : wbar ≤ 1) (s : State) (Ms : List Message)
    (L : QueryLog SigningSpec) (d : Multiset View) (n : ℕ) {k k' : ℕ} (hk : k ≤ k') (p : Pair) :
    candValueG parameter data W wbar s Ms L d n k p ≤ candValueG parameter data W wbar s Ms L d n k' p :=
  termO_mono hw (hW _) s Ms L _ d n hk

theorem hValueG_mono (hW : WitnessProps W) (hw : wbar ≤ 1) (hb0 : b0 ≠ ⊤) (s : State) (Ms : List Message)
    (L : QueryLog SigningSpec) (d : Multiset View) (n : ℕ) {k k' : ℕ} (hk : k ≤ k') :
    hValueG parameter data W wbar b0 s Ms L d n k ≤ hValueG parameter data W wbar b0 s Ms L d n k' :=
  termO_mono hw (excessW_props hW hb0) s Ms L _ d n hk

theorem candG_mono (hW : WitnessProps W) (hw : wbar ≤ 1) (s : State) (Ms : List Message)
    (L : QueryLog SigningSpec) (d : Multiset View) (n : ℕ) {k k' : ℕ} (hk : k ≤ k') (q : Pair) :
    candG parameter data W wbar Fail s Ms L d n k q ≤ candG parameter data W wbar Fail s Ms L d n k' q := by
  unfold candG
  split_ifs
  · exact le_rfl
  · exact candValueG_mono wbar hW hw s Ms L d n hk q
  · exact le_rfl

theorem coreG_mono (hW : WitnessProps W) (hw : wbar ≤ 1) (hb0 : b0 ≠ ⊤) (s : State) (P : List Pair)
    (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View) (n : ℕ) {k k' : ℕ} (hk : k ≤ k') :
    coreG parameter data W wbar b0 Fail s P Ms L d n k ≤ coreG parameter data W wbar b0 Fail s P Ms L d n k' := by
  unfold coreG
  refine add_le_add (add_le_add (List.sum_le_sum fun q _ => candG_mono wbar Fail hW hw s Ms L d n hk q) ?_) le_rfl
  exact mul_le_mul' (by exact_mod_cast hk) (add_le_add (hValueG_mono wbar b0 hW hw hb0 s Ms L d n hk) le_rfl)

/-- **A new pair.** Touching a new pair costs one future pair and at most the baseline. -/
theorem coreG_newPair (hW : WitnessProps W) (hw : wbar ≤ 1) (hb0 : b0 ≠ ⊤) {s : State} {P : List Pair}
    {Ms : List Message} (hP : PInv parameter data s P) (hM : MInv parameter data s Ms) {p : Pair}
    (hp0 : s.cache (pblk parameter data p firstCall) = none) (L : QueryLog SigningSpec)
    (hrate : MsgLive L p.1 → Rate parameter data wbar s p.1) (d : Multiset View) (n k : ℕ) :
    pairE (fun u => coreG parameter data W wbar b0 Fail (withPair parameter data s p u)
      (addPair parameter P p u) (addMsg Ms p.1) L d n k) ≤
      coreG parameter data W wbar b0 Fail s P Ms L d n (k + 1) + b0 := by
  set Ms' := addMsg Ms p.1 with hMs'
  set φ := failMass Fail with hφ
  have hpP := not_mem_of_fresh hP hp0
  set Wp : View → ℝ≥0∞ := fun v => termO parameter data wbar s Ms L (· = p) (W v) d n k with hWp
  set H := hValueG parameter data W wbar b0 s Ms L d n (k + 1) with hH
  set S := (P.map (candG parameter data W wbar Fail s Ms L d n (k + 1))).sum with hS
  -- the candidates of the old pairs
  have h2 : ∀ q ∈ P, pairE (fun u => candG parameter data W wbar Fail (withPair parameter data s p u) Ms' L d n k q) ≤
      candG parameter data W wbar Fail s Ms L d n (k + 1) q := by
    intro q hq
    have hqp : q ≠ p := fun h => hpP (h ▸ hq)
    have hv : ∀ u, pview parameter data (withPair parameter data s p u) q = pview parameter data s q :=
      fun u => pview_withPair_other s p q hqp u
    unfold candG candValueG
    simp only [hv]
    split_ifs
    · simp only [pairE_const, le_refl]
    · exact termO_newPair hw (hW _) hM p hp0 L _ hrate d n k
    · simp only [pairE_const, le_refl]
  -- the candidate of the new pair
  have hnew : ∀ u, Landed parameter (blockIndex (u firstCall)) →
      candG parameter data W wbar Fail (withPair parameter data s p u) Ms' L d n k p ≤
        (if (viewOf u).1 ∈ Fail then 1 else 0) + Wp (viewOf u) := by
    intro u hl
    unfold candG candValueG
    rw [pview_withPair_self]
    by_cases hu : Unsigned L p
    · rw [ite_eq_left hu]
      by_cases hF : (viewOf u).1 ∈ Fail
      · rw [ite_eq_left hF, ite_eq_left hF]
        exact le_self_add
      · rw [ite_eq_right hF, ite_eq_right hF, zero_add]
        exact termO_stop (hW _) hM p hp0 L (· = p) rfl u hl d n k
    · rw [ite_eq_right hu]
      exact bot_le
  have hpoint : ∀ u, coreG parameter data W wbar b0 Fail (withPair parameter data s p u)
      (addPair parameter P p u) Ms' L d n k ≤
      ((if Landed parameter (blockIndex (u firstCall)) then (fun v : View => (if v.1 ∈ Fail then 1 else 0) + Wp v) (viewOf u)
          else 0) +
        (P.map fun q => candG parameter data W wbar Fail (withPair parameter data s p u) Ms' L d n k q).sum) +
      k * (hValueG parameter data W wbar b0 (withPair parameter data s p u) Ms' L d n k + φ) + n * φ := by
    intro u
    unfold coreG
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    unfold addPair
    by_cases hl : Landed parameter (blockIndex (u firstCall))
    · rw [ite_eq_left hl, ite_eq_left hl, List.map_cons, List.sum_cons]
      exact add_le_add (hnew u hl) le_rfl
    · rw [ite_eq_right hl, ite_eq_right hl, zero_add]
  refine le_trans (pairE_mono hpoint) ?_
  simp only [pairE_add, pairE_const_mul, pairE_const, pairE_list_sum]
  have h1 : pairE (fun u => if Landed parameter (blockIndex (u firstCall)) then
      (fun v : View => (if v.1 ∈ Fail then 1 else 0) + Wp v) (viewOf u) else 0) =
      landing * (φ + freshAvg Finset.univ Wp) := by
    rw [pairE_landed parameter (fun v => (if v.1 ∈ Fail then 1 else 0) + Wp v) 0, mul_zero, add_zero, freshAvg_add]
    rfl
  have h3 : pairE (fun u => hValueG parameter data W wbar b0 (withPair parameter data s p u) Ms' L d n k) ≤ H :=
    termO_newPair hw (excessW_props hW hb0) hM p hp0 L _ hrate d n k
  have hfresh : landing * freshAvg Finset.univ Wp ≤ b0 + H := by
    refine le_trans (fresh_forecastG wbar b0 hw s Ms L (· = p) d n k) (add_le_add le_rfl ?_)
    refine le_trans (termO_excl_mono (excessW_props hW hb0) s Ms L (fun _ h => False.elim h) d n k) ?_
    exact hValueG_mono wbar b0 hW hw hb0 s Ms L d n (Nat.le_succ k)
  have hφ1 : landing * φ ≤ φ := mul_le_of_le_one_left' landing_le_one
  have hSle : (P.map fun q => pairE fun u => candG parameter data W wbar Fail (withPair parameter data s p u) Ms' L d n k q).sum ≤
      S := List.sum_le_sum fun q hq => h2 q hq
  rw [h1]
  unfold coreG
  calc landing * (φ + freshAvg Finset.univ Wp) +
        (P.map fun q => pairE fun u => candG parameter data W wbar Fail (withPair parameter data s p u) Ms' L d n k q).sum +
        k * (pairE (fun u => hValueG parameter data W wbar b0 (withPair parameter data s p u) Ms' L d n k) + φ) + n * φ
      ≤ φ + (b0 + H) + S + k * (H + φ) + n * φ := by
        rw [mul_add]
        gcongr
    _ = S + ((k : ℝ≥0∞) + 1) * (H + φ) + n * φ + b0 := by ring
    _ = _ := by push_cast; ring

end NewPairG

/-! ### Order and congruence -/

section OrderG

variable {parameter : PublicParameter} {data : PublicData} {W : View → Multiset View → ℝ≥0∞} (wbar b0 : ℝ≥0∞)
  (Fail : Finset (Fin (2 ^ subtreeHeight)))

/-- The potential sees the state only through the digest blocks. -/
theorem coreG_congr {s s' : State}
    (h : ∀ q, s'.cache (pblk parameter data q firstCall) = s.cache (pblk parameter data q firstCall))
    (hv : ∀ q, LandedIn parameter data s q → ∀ call,
      s'.cache (pblk parameter data q call) = s.cache (pblk parameter data q call))
    {P : List Pair} (hPl : ∀ q ∈ P, LandedIn parameter data s q)
    (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View) (n k : ℕ) :
    coreG parameter data W wbar b0 Fail s' P Ms L d n k = coreG parameter data W wbar b0 Fail s P Ms L d n k := by
  have hpv : ∀ q ∈ P, pview parameter data s' q = pview parameter data s q :=
    fun q hq => pview_congr parameter data (hv q (hPl q hq))
  unfold coreG hValueG candG candValueG
  rw [termO_blocks wbar h hv, List.map_congr_left fun q hq => by rw [hpv q hq, termO_blocks wbar h hv]]

/-- A grown state with the same digest blocks has no larger potential. -/
theorem potG_grow (hW : WitnessProps W) {gate : State → Prop}
    (hgate : ∀ s s' : State, Extends s s' → gate s → gate s') (hw : wbar ≤ 1) (hb0 : b0 ≠ ⊤) {s s' : State}
    (hext : Extends s s')
    (h : ∀ q, s'.cache (pblk parameter data q firstCall) = s.cache (pblk parameter data q firstCall))
    (hv : ∀ q, LandedIn parameter data s q → ∀ call,
      s'.cache (pblk parameter data q call) = s.cache (pblk parameter data q call))
    {P : List Pair} (hPl : ∀ q ∈ P, LandedIn parameter data s q)
    (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View) {k k' : ℕ} (hk : k ≤ k') :
    potG parameter data W wbar b0 Fail gate s' P Ms L d k ≤ potG parameter data W wbar b0 Fail gate s P Ms L d k' := by
  unfold potG
  by_cases hr : gate s' ∨ signatureLimit < L.length
  · rw [ite_eq_left hr]; exact bot_le
  · have hr' : ¬(gate s ∨ signatureLimit < L.length) := fun h' =>
      hr (h'.imp (hgate s s' hext) id)
    rw [ite_eq_right hr, ite_eq_right hr', coreG_congr wbar b0 Fail h hv hPl]
    exact coreG_mono wbar b0 Fail hW hw hb0 s P Ms L d _ hk

end OrderG

/-! ### The potential after signing a message for the first time -/

section SignPointG

variable (parameter : PublicParameter) (data : PublicData) (W : View → Multiset View → ℝ≥0∞) (wbar b0 : ℝ≥0∞)
  (Fail : Finset (Fin (2 ^ subtreeHeight))) (m : Message) (s : State) (P : List Pair) (Ms : List Message)
  (L : QueryLog SigningSpec) (d : Multiset View)

/-- Bound for one outcome of a signing call. -/
noncomputable def canonG (n k : ℕ) (out : Run HashInput Coordinate (Option Signature) × State) : ℝ≥0∞ :=
  freshNewWeight parameter data m s (fun v => if v.1 ∈ Fail then 1 else 0) out +
  (P.map fun q => if Unsigned L q then (if (pview parameter data s q).1 ∈ Fail then 1 else
      creations Finset.univ landing (fun J => upperO parameter data wbar m s n d (W (pview parameter data s q))
        (restMsgs m L Ms) (· = q) out J) k []) else 0).sum +
  k * (creations Finset.univ landing (fun J => upperO parameter data wbar m s n d (excessW W b0)
      (restMsgs m L Ms) (fun _ => False) out J) k [] + failMass Fail) +
  n * failMass Fail

/-- The bound for one signing outcome with the gate and the signature limit: zero once the gate is
on or no signature is left. -/
noncomputable def canonL (gate : State → Prop) (K : ℕ) (out : Run HashInput Coordinate (Option Signature) × State) :
    ℝ≥0∞ :=
  if gate s ∨ signatureLimit ≤ L.length then 0
  else canonG parameter data W wbar b0 Fail m s P Ms L d (signatureLimit - (L.length + 1)) K out

end SignPointG

section SignPointMainG

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) {W : View → Multiset View → ℝ≥0∞} (wbar b0 : ℝ≥0∞)
  (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot : ℕ) (m : Message)

/-- **The potential after one signing outcome.** -/
theorem sign_pointG_level (hW : WitnessProps W) {gate : State → Prop}
    (hgate : ∀ s s' : State, Extends s s' → gate s → gate s')
    (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hfail : ∀ ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hw : wbar ≤ 1) (hb0 : b0 ≠ ⊤) (budget : ℕ) (s : State) (P : List Pair) (Ms : List Message)
    (L : QueryLog SigningSpec) (d : Multiset View) (R : List Coordinate) (hprep : Prepared initial s)
    (hP : PInv parameter data s P) (hM : MInv parameter data s Ms) (hD : DInv R d)
    (hC : CountInv parameter data Qtot s budget)
    (out : Run HashInput Coordinate (Option Signature) × State)
    (hout : out ∈ support (interp tg initial model (signCostSource parameter data m) budget s))
    (r : Option Signature) (hr : out.1.1 = some r) {k' K : ℕ} (hk : k' ≤ K) :
    potG parameter data W wbar b0 Fail gate out.2 (newPairs parameter data m s out.2 ++ P) (addMsg Ms m)
        (L ++ [⟨m, r⟩]) (discAfter parameter data m s d out) k' ≤
      canonL parameter data W wbar b0 Fail m s P Ms L d gate K out := by
  unfold canonL
  obtain ⟨_, hP', _, _, _, hview⟩ := sign_paramsS tg initial model Fail Qtot hparse hfail budget
    s P Ms d R hprep hP hM hD hC out hout r hr
  have hext := interp_extends tg initial model _ budget s out hout
  have hpost := source_post tg initial model parameter data m (fun ρ call => hparse (m, ρ) call) Fail hfail
    budget s hprep out hout r hr
  have hshape := sign_shape parameter data Fail m hpost out rfl hr
  unfold potG
  by_cases hcase : gate out.2 ∨ signatureLimit < (L ++ [⟨m, r⟩] : QueryLog SigningSpec).length
  · rw [ite_eq_left hcase]; exact bot_le
  rw [ite_eq_right hcase]
  have hreal : ¬gate s := fun h => hcase (Or.inl (hgate s out.2 hext h))
  have hlen : L.length < signatureLimit := by
    have := hcase
    simp only [List.length_append, List.length_singleton, not_or, not_lt] at this
    omega
  rw [ite_eq_right (by push Not; exact ⟨hreal, hlen⟩)]
  have hn : signatureLimit - (L ++ [⟨m, r⟩] : QueryLog SigningSpec).length = signatureLimit - (L.length + 1) := by simp
  rw [hn]
  set n := signatureLimit - (L.length + 1) with hndef
  unfold coreG canonG
  rw [List.map_append, List.sum_append]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
  · -- new pairs: only a failed fresh pair stays a candidate
    rcases hshape with ⟨hnew, _⟩ | ⟨ρ, u, hnew, _, h0, hl, hs0, _, hfl, hsig⟩ | ⟨_, _, _, hnew, _⟩
    · unfold newPairs; rw [hnew]; simp
    · have hv : pview parameter data out.2 (m, ρ) = viewOf u := pview_of_pcache (q := (m, ρ)) h0
      have hlist : newPairs parameter data m s out.2 = [(m, ρ)] := by
        unfold newPairs; rw [hnew, Finset.toList_singleton]; rfl
      rw [hlist]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      refine le_trans ?_ (freshNewWeight_ge hr hs0 h0 hl (fun v => if v.1 ∈ Fail then 1 else 0))
      unfold candG
      rw [hv]
      split_ifs with hu hF hF'
      · exact le_rfl
      · exfalso
        rcases r with _ | sig
        · exact hF (hfl rfl)
        · exact not_unsigned_signed (m := m) (L := L) (sig := sig) (by rw [hsig sig rfl]; exact hu)
      · exact bot_le
      · exact le_rfl
    · unfold newPairs; rw [hnew]; simp
  · -- old candidates
    refine List.sum_le_sum fun q hq => ?_
    unfold candG
    by_cases hU' : Unsigned (L ++ [⟨m, r⟩] : QueryLog SigningSpec) q
    · have hU := unsigned_of_append hU'
      rw [ite_eq_left hU', ite_eq_left hU, hview q hq]
      split_ifs with hF
      · exact le_rfl
      · unfold candValueG
        rw [hview q hq]
        refine post_term_leO tg initial model parameter data wbar Fail m hw (hW _) hparse hfail budget s Ms L d
          hprep out hout r hr (· = q) (fun sig hsig _ heq => ?_) n hk
        subst hsig
        exact not_unsigned_signed (m := m) (L := L) (by rw [heq]; exact hU')
    · rw [ite_eq_right hU']
      exact bot_le
  · -- the excess forecast
    refine mul_le_mul' (by exact_mod_cast hk) (add_le_add ?_ le_rfl)
    unfold hValueG
    exact post_term_leO tg initial model parameter data wbar Fail m hw (excessW_props hW hb0) hparse hfail budget
      s Ms L d hprep out hout r hr (fun _ => False) (fun _ _ _ h => h) n hk

/-- **The signing step in expectation**, for a message signed for the first time. -/
theorem sign_expectG_level (hW : WitnessProps W) (gate : State → Prop)
    (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hb0 : b0 ≠ ⊤) (budget K : ℕ) (s : State) (P : List Pair) (Ms : List Message)
    (L : QueryLog SigningSpec) (hm : MsgLive L m) (d : Multiset View) (hM : MInv parameter data s Ms)
    (hinv : PairInv parameter data m s) :
    ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
        canonL parameter data W wbar b0 Fail m s P Ms L d gate K out ≤
      potG parameter data W wbar b0 Fail gate s P Ms L d K := by
  unfold canonL
  by_cases hcase : gate s ∨ signatureLimit ≤ L.length
  · simp only [ite_eq_left hcase, mul_zero, tsum_zero]
    exact bot_le
  simp only [ite_eq_right hcase]
  have hcase' : ¬gate s ∧ L.length < signatureLimit := by push Not at hcase; exact hcase
  have hlen := hcase'.2
  unfold potG
  rw [ite_eq_right (by rintro (h | h); exact hcase'.1 h; omega)]
  set n := signatureLimit - (L.length + 1) with hn
  have hn1 : signatureLimit - L.length = n + 1 := by omega
  rw [hn1]
  have hparse' : ∀ ρ call, model.parse (GraphView.pblk parameter data m ρ call) = none :=
    fun ρ call => hparse (m, ρ) call
  have hkind' : ∀ ρ call, tg.kind (GraphView.pblk parameter data m ρ call) = .none :=
    fun ρ call => hkind (m, ρ) call
  have hmass : ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] ≤ 1 :=
    (OracleComp.tsum_prEvent_le_one _)
  have hFN : ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
      freshNewWeight parameter data m s (fun v => if v.1 ∈ Fail then 1 else 0) out ≤ failMass Fail :=
    fresh_expectO tg initial model hparse' hkind' hinv _ budget
  have hT : ∀ q ∈ P, ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
      (if Unsigned L q then (if (pview parameter data s q).1 ∈ Fail then 1 else
        creations Finset.univ landing (fun J => upperO parameter data wbar m s n d (W (pview parameter data s q))
          (restMsgs m L Ms) (· = q) out J) K []) else 0) ≤
      candG parameter data W wbar Fail s Ms L d (n + 1) K q := by
    intro q _
    unfold candG
    split_ifs
    · rw [ENNReal.tsum_mul_right, mul_one]; exact hmass
    · unfold candValueG
      rw [termO_eq_cons hm hM]
      exact term_expectO tg initial model hparse' hkind' hinv (hW _) _ _ budget K
    · simp
  have hH : ∑' out, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = out] *
      creations Finset.univ landing (fun J => upperO parameter data wbar m s n d (excessW W b0)
        (restMsgs m L Ms) (fun _ => False) out J) K [] ≤ hValueG parameter data W wbar b0 s Ms L d (n + 1) K := by
    unfold hValueG
    rw [termO_eq_cons hm hM]
    exact term_expectO tg initial model hparse' hkind' hinv (excessW_props hW hb0) _ _ budget K
  unfold canonG coreG
  simp only [mul_add, tsum_add]
  rw [tsum_list_sum]
  calc _ ≤ failMass Fail + (P.map (candG parameter data W wbar Fail s Ms L d (n + 1) K)).sum +
        (K * hValueG parameter data W wbar b0 s Ms L d (n + 1) K + K * failMass Fail) +
          n * failMass Fail := by
        refine add_le_add (add_le_add (add_le_add hFN (List.sum_le_sum hT)) (add_le_add ?_ ?_)) ?_
        · simp only [mul_left_comm _ (K : ℝ≥0∞), ENNReal.tsum_mul_left]
          exact mul_le_mul_right hH _
        · rw [ENNReal.tsum_mul_right]; exact mul_le_of_le_one_left' hmass
        · rw [ENNReal.tsum_mul_right]; exact mul_le_of_le_one_left' hmass
    _ = _ := by push_cast; ring

end SignPointMainG

end FORS.Security.ForsPotential
end

end
