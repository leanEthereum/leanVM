module

public import FORS.SmallBudget.Linear.Step
public import FORS.Classification.SignedReveals
public import FORS.LazyRun.HonestRead
public import FORS.CoverPotential.GenericWitness
public import FORS.SmallBudget.Linear.ForsSteps
public import FORS.ScanSigner.Scan

-- FORS/Classification/WinRefined.lean
section

@[expose] public section

/-! Deterministic core of the refined classification: a winning non-stopped run of the rich
program, started from knowledge that also exposes the chain values at and above the prepared
word of every retained key, yields a cached first-order hit or one of the paired events of
`badA`. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenBridge

variable [Params]

open Concrete Completeness _root_.FORS.Security.Graph GraphCorrectness TargetAssignment HiddenGraph Assembly SeedModel Reduce Eager

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-! ### First-order inputs -/

/-- A second-order tweakable input is a chain input outside the retained keys' above-word steps or a
FORS leaf input. -/
theorem secondOrder_tweakable {parameter : PublicParameter} {results : OtsKey → Option (Counter × Encoding)}
    {domain : HashDomain} {payload : HashInput}
    (h : SecondOrderInput parameter results (tweakableHashInput parameter domain payload)) :
    (∃ lay tree leaf chain step, domain = .chain lay tree leaf chain step ∧
      ¬(PrunedGraph.KeyActive parameter lay tree leaf ∧
        (preparedWord results (lay, tree, leaf) chain).val ≤ step.val)) ∨
    ∃ index κ leaf, domain = .forsLeaf index κ leaf := by
  rcases h with ⟨lay, tree, leaf, chain, step, payload', heq, hnot⟩ | ⟨index, κ, leaf, payload', heq⟩
  · have hf := (tweakableInput_injective heq).1
    left
    refine ⟨lay, tree, leaf, chain, step, ?_, hnot⟩
    cases domain with
    | chain => exact hashFields_injective trivial trivial hf
    | _ => simp [hashDomainFields, tweakFields, treeFields, forsFields] at hf
  · unfold fleafInput at heq
    have hf := (tweakableInput_injective heq).1
    right
    refine ⟨index, κ, leaf, ?_⟩
    cases domain with
    | forsLeaf => exact hashFields_injective trivial trivial hf
    | node => simp [hashDomainFields, tweakFields, treeFields, forsFields] at hf
    | _ => exact absurd (hashFields_injective (by trivial) (by trivial) hf) (by simp)

/-- A tweakable input outside the chain and FORS leaf domains is first order. -/
theorem not_secondOrder (parameter : PublicParameter) (results : OtsKey → Option (Counter × Encoding))
    (domain : HashDomain) (payload : HashInput)
    (hchain : ∀ lay tree leaf chain step, domain ≠ .chain lay tree leaf chain step)
    (hfts : ∀ index κ leaf, domain ≠ .forsLeaf index κ leaf) :
    ¬SecondOrderInput parameter results (tweakableHashInput parameter domain payload) := by
  intro h
  rcases secondOrder_tweakable h with ⟨lay, tree, leaf, chain, step, heq, -⟩ | ⟨index, κ, leaf, heq⟩
  · exact hchain _ _ _ _ _ heq
  · exact hfts _ _ _ heq

/-- A chain input of a retained key at or above its prepared word is first order. -/
theorem not_secondOrder_chain (parameter : PublicParameter) (results : OtsKey → Option (Counter × Encoding))
    (key : OtsKey) (chain : ChainIndex) (step : ChainStep) (payload : Digest)
    (h : PrunedGraph.KeyActive parameter key.1 key.2.1 key.2.2 ∧ (preparedWord results key chain).val ≤ step.val) :
    ¬SecondOrderInput parameter results (chainInput parameter key chain step payload) := by
  intro hs
  rcases secondOrder_tweakable (domain := .chain key.1 key.2.1 key.2.2 chain step) hs with
    ⟨lay', tree', leaf', chain', step', heq, hnot⟩ | ⟨index, κ, leaf, heq⟩
  · simp only [HashDomain.chain.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    exact hnot h
  · cases heq

section Sample

variable (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs) (table : HiddenGraph.Table)

/-- A first-order target hit at a recorded, non-canonical query is a cached first-order hit. -/
theorem cached_hitA (htable : tableExtending (knownOf (truncateHash parameterOutput) fixed) table = table)
    (results : OtsKey → Option (Counter × Encoding)) (cacheF : QueryCache HashSpec)
    (f : QueryImpl HashSpec Id) (entries : List (HiddenCost.Entry HashInput))
    (hagree : ∀ input, Sum.inl input ∈ entries →
      f input = finalFn (sampleModel parameterOutput highs) table cacheF input)
    (hcached : CachedQueries (sampleModel parameterOutput highs) table cacheF entries)
    (input : HashInput) (hentry : Sum.inl input ∈ entries)
    (hmem : truncateHash (f input) ∈ targets (truncateHash parameterOutput)
      (compTable parameterOutput fixed highs remaining table results) input)
    (hfirst : ¬SecondOrderInput (truncateHash parameterOutput) results input)
    (hmsg : ¬ForsSigner.IsMsgInput input) :
    CacheMatch.Bad (targetsA (truncateHash parameterOutput) results
      (compTable parameterOutput fixed highs remaining table results)) cacheF := by
  have hnot := not_canonicalRow_of_target parameterOutput fixed highs remaining table htable
    results input ⟨_, hmem⟩
  obtain ⟨answer, hanswer⟩ := Option.ne_none_iff_exists'.mp (hcached input hentry hnot)
  have hfin := finalFn_unparsed parameterOutput highs table cacheF input hnot
  rw [hanswer] at hfin
  refine ⟨input, answer, hanswer, ?_⟩
  have hvalue : f input = answer := (hagree input hentry).trans hfin
  unfold targetsA
  rw [ite_eq_right hfirst, ite_eq_right hmsg, ← hvalue]
  exact hmem

/-- A recorded query that is not a correct guess is cached with its answer. -/
theorem cached_read (cacheF : QueryCache HashSpec) (f : QueryImpl HashSpec Id)
    (entries : List (HiddenCost.Entry HashInput))
    (hagree : ∀ input, Sum.inl input ∈ entries →
      f input = finalFn (sampleModel parameterOutput highs) table cacheF input)
    (hcached : CachedQueries (sampleModel parameterOutput highs) table cacheF entries)
    (input : HashInput) (hentry : Sum.inl input ∈ entries)
    (hnot : ∀ query, (sampleModel parameterOutput highs).parse input = some query →
      ¬query.2 = table ((sampleModel parameterOutput highs).incoming query.1)) :
    cacheF input = some (f input) := by
  obtain ⟨answer, hanswer⟩ := Option.ne_none_iff_exists'.mp (hcached input hentry hnot)
  have hfin := finalFn_unparsed parameterOutput highs table cacheF input hnot
  rw [hanswer] at hfin
  rw [hanswer, (hagree input hentry).trans hfin]
  rfl

/-- A chain input whose payload is not the table value is not a correct guess. -/
theorem chain_not_row (key : OtsKey)
    (hactive : PrunedGraph.KeyActive (truncateHash parameterOutput) key.1 key.2.1 key.2.2)
    (chain : ChainIndex) (step : ChainStep) (payload : Digest)
    (hne : payload ≠ table (.chain key.1 key.2.1 key.2.2 chain ⟨step.val, by have := step.isLt; omega⟩)) :
    ∀ query, (sampleModel parameterOutput highs).parse
      (chainInput (truncateHash parameterOutput) key chain step payload) = some query →
      ¬query.2 = table ((sampleModel parameterOutput highs).incoming query.1) := by
  intro query hparse hmatch
  have hp : (sampleModel parameterOutput highs).parse
      (chainInput (truncateHash parameterOutput) key chain step payload) =
      some (.chain key.1 key.2.1 key.2.2 chain step, payload) := by
    rw [sampleModel_parse]
    exact parse_input _ _ (.chain key.1 key.2.1 key.2.2 chain step, payload) hactive
  rw [hp, Option.some.injEq] at hparse
  subst hparse
  rw [sampleModel_incoming] at hmatch
  exact hne hmatch

/-- A FORS leaf input whose payload is not the table secret is not a correct guess. -/
theorem fleaf_not_row (index : Index) (κ : FTree) (leaf : FLeaf) (payload : Digest)
    (hne : payload ≠ table (.fors index κ leaf 0)) :
    ∀ query, (sampleModel parameterOutput highs).parse
      (fleafInput (truncateHash parameterOutput) index κ leaf payload) = some query →
      ¬query.2 = table ((sampleModel parameterOutput highs).incoming query.1) := by
  intro query hparse hmatch
  have hp : (sampleModel parameterOutput highs).parse
      (fleafInput (truncateHash parameterOutput) index κ leaf payload) =
      some (.fleaf index κ leaf, payload) := by
    rw [sampleModel_parse]
    exact parse_input _ _ (.fleaf index κ leaf, payload) trivial
  rw [hp, Option.some.injEq] at hparse
  subst hparse
  rw [sampleModel_incoming] at hmatch
  exact hne hmatch

end Sample

/-! ### Reachable coordinates from exposed knowledge -/

section Reach

variable (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (results : OtsKey → Option (Counter × Encoding)) (known : HiddenReveal.Knowledge Coordinate)
  (hknown : ∀ c v, known c = some v →
    knownOf (truncateHash parameterOutput) fixed c = some v ∨ AboveWord (truncateHash parameterOutput) results c)

include hknown in
/-- A coordinate reachable from exposed knowledge is reachable from the fixed knowledge and the
reveals together with the above-word coordinates. -/
theorem reach_expose (reveals : List Coordinate) {coordinate : Coordinate}
    (h : Reach (sampleModel parameterOutput highs) known reveals coordinate) :
    Reach (sampleModel parameterOutput highs) (knownOf (truncateHash parameterOutput) fixed)
      (reveals ++ aboveList (truncateHash parameterOutput) results) coordinate :=
  reach_mono _ (fun c v hc => by
      rcases hknown c v hc with h | h
      · exact .known c v h
      · exact .reveal c (List.mem_append_right _ (mem_aboveList.mpr h)))
    (fun c hc => .reveal c (List.mem_append_left _ hc)) h

include hknown in
/-- A queried canonical FORS secret was revealed: exposure adds no FORS secrets. -/
theorem queried_fleaf_revealedA (table : HiddenGraph.Table) (reveals : List Coordinate)
    (entries : List (HiddenCost.Entry HashInput))
    (hguess : NoHiddenGuess (sampleModel parameterOutput highs) table known reveals entries)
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
  have hmem' := reach_fors parameterOutput highs fixed _ _
    (reach_expose parameterOutput fixed highs results known hknown reveals hreach) index κ leaf rfl
  rcases List.mem_append.mp hmem' with h | h
  · exact h
  · exact False.elim (mem_aboveList.mp h)

include hknown in
/-- A queried canonical chain value of a retained key is at or above its prepared word. -/
theorem queried_chain_reachA (table : HiddenGraph.Table) (reveals : List Coordinate)
    (entries : List (HiddenCost.Entry HashInput))
    (hguess : NoHiddenGuess (sampleModel parameterOutput highs) table known reveals entries)
    (key : OtsKey) (hactive : PrunedGraph.KeyActive (truncateHash parameterOutput) key.1 key.2.1 key.2.2)
    (hreveals : ∀ (chain : ChainIndex) (position : Digit),
      Coordinate.chain key.1 key.2.1 key.2.2 chain position ∈ reveals →
        (preparedWord results key chain).val ≤ position.val)
    (chain : ChainIndex) (step : ChainStep)
    (hmem : Sum.inl (tweakableHashInput (truncateHash parameterOutput) (.chain key.1 key.2.1 key.2.2 chain step)
      (bytesLE 16 (table (.chain key.1 key.2.1 key.2.2 chain ⟨step.val, by have := step.isLt; omega⟩)))) ∈
        entries) :
    (preparedWord results key chain).val ≤ step.val := by
  have hparse : (sampleModel parameterOutput highs).parse
      (tweakableHashInput (truncateHash parameterOutput) (.chain key.1 key.2.1 key.2.2 chain step)
        (bytesLE 16 (table (.chain key.1 key.2.1 key.2.2 chain ⟨step.val, by have := step.isLt; omega⟩)))) =
      some (.chain key.1 key.2.1 key.2.2 chain step,
        table (.chain key.1 key.2.1 key.2.2 chain ⟨step.val, by have := step.isLt; omega⟩)) := by
    rw [sampleModel_parse]
    exact parse_input _ _ (.chain key.1 key.2.1 key.2.2 chain step, _) hactive
  have hreach := hguess _ hmem _ hparse (by rw [sampleModel_incoming]; rfl)
  rw [sampleModel_incoming] at hreach
  refine reach_chain parameterOutput highs fixed _ key.1 key.2.1 key.2.2 hactive (preparedWord results key) ?_ _
    (reach_expose parameterOutput fixed highs results known hknown reveals hreach) chain _ rfl
  intro chain' position hposition
  rcases List.mem_append.mp hposition with h | h
  · exact hreveals chain' position h
  · exact (mem_aboveList.mp h).2

include hknown in
/-- A recorded chain query below the prepared word of a retained key is not a correct guess. -/
theorem chain_below_ne (table : HiddenGraph.Table) (reveals : List Coordinate)
    (entries : List (HiddenCost.Entry HashInput))
    (hguess : NoHiddenGuess (sampleModel parameterOutput highs) table known reveals entries)
    (key : OtsKey) (hactive : PrunedGraph.KeyActive (truncateHash parameterOutput) key.1 key.2.1 key.2.2)
    (hreveals : ∀ (chain : ChainIndex) (position : Digit),
      Coordinate.chain key.1 key.2.1 key.2.2 chain position ∈ reveals →
        (preparedWord results key chain).val ≤ position.val)
    (chain : ChainIndex) (step : ChainStep) (payload : Digest)
    (hlt : step.val < (preparedWord results key chain).val)
    (hmem : Sum.inl (chainInput (truncateHash parameterOutput) key chain step payload) ∈ entries) :
    payload ≠ table (.chain key.1 key.2.1 key.2.2 chain ⟨step.val, by have := step.isLt; omega⟩) := by
  intro heq
  rw [heq] at hmem
  have hle := queried_chain_reachA parameterOutput fixed highs results known hknown table reveals entries
    hguess key hactive hreveals chain step hmem
  omega

end Reach

/-! ### First-order hits at explicit inputs -/

section Hits

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (seed : MasterSeed)
  (labels : CanonicalGraphLabels) (hconsistent : Consistent f parameter seed labels)

include hconsistent in
/-- A tree hit at a queried node input, which is first order. -/
theorem treeHit_hitA (hboundary : BoundaryCorrect f parameter seed labels) (pk : PublicKey)
    (hparameter : pk.parameter = parameter) (message : Message) (signature : Signature) (j : Nat)
    (h : SignatureWitness.TreeHit f pk seed message signature j) :
    ∃ input ∈ SignatureWitness.trace f pk message signature,
      truncateHash (f input) ∈ targets parameter (graphTable f parameter seed labels) input ∧
      (∀ results, ¬SecondOrderInput parameter results input) ∧ ¬ForsSigner.IsMsgInput input := by
  obtain ⟨_, _, _, _, _, _, hmem, hhit⟩ :=
    treeHit_input f parameter seed labels hconsistent hboundary pk hparameter message signature j h
  refine ⟨_, hmem, hhit, fun results => ?_, merkleInput_not_msg _ _ _ _ _ _ _⟩
  unfold merkleInput
  exact not_secondOrder _ _ _ _ (fun _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)

include hconsistent in
/-- A FORS node match hits at a queried first-order input. -/
theorem nodeException_hitA (index : Index) (leaves : FTree → FLeaf) (opening : FTree → TreeOpening)
    (h : Fors.NodeException f parameter index seed leaves opening) :
    ∃ input ∈ queriedInputs f (forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey),
      truncateHash (f input) ∈ targets parameter (graphTable f parameter seed labels) input ∧
      (∀ results, ¬SecondOrderInput parameter results input) ∧ ¬ForsSigner.IsMsgInput input := by
  obtain ⟨κ, level, hlevel, hm⟩ := h
  refine ⟨_, Fors.nodeInput_mem f parameter index leaves opening κ level hlevel,
    nodeMatch_hit f parameter seed labels hconsistent index leaves opening κ level hlevel hm, fun results => ?_,
    merkleInput_not_msg _ _ _ _ _ _ _⟩
  unfold merkleInput
  rw [forsDomain_succ index κ (leaves κ) level hlevel]
  exact not_secondOrder _ _ _ _ (fun _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)

include hconsistent in
/-- A FORS roots match hits at the queried `T_k` input, which is first order. -/
theorem rootsMatch_hitA (index : Index) (leaves : FTree → FLeaf) (opening : FTree → TreeOpening)
    (h : Fors.RootsMatch f parameter index seed (Fors.roots f parameter index leaves opening)) :
    ∃ input ∈ queriedInputs f (forsRecover parameter index leaves opening >>= forsPublicKey parameter index
        : OracleComp HashSpec Digest),
      truncateHash (f input) ∈ targets parameter (graphTable f parameter seed labels) input ∧
      (∀ results, ¬SecondOrderInput parameter results input) ∧ ¬ForsSigner.IsMsgInput input :=
  ⟨_, Fors.rootsInput_mem f parameter index leaves opening,
    rootsMatch_hit f parameter seed labels hconsistent index _ h, fun _ =>
      not_secondOrder _ _ _ _ (fun _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h),
    ForsSigner.not_msg_tweakable _ _ _ (by rw [rootsPayload_length]; omega)⟩

end Hits

/-! ### FORS leaf contacts -/

/-- A FORS leaf match at a recorded input is a leaf contact at the tree's selected leaf. -/
theorem leafMatch_contact (parameterOutput : HashOutput) (highs : CoordinateHighs) (table : HiddenGraph.Table)
    (cacheF : QueryCache HashSpec) (f : QueryImpl HashSpec Id) (entries : List (HiddenCost.Entry HashInput))
    (hagree : ∀ input, Sum.inl input ∈ entries →
      f input = finalFn (sampleModel parameterOutput highs) table cacheF input)
    (hcached : CachedQueries (sampleModel parameterOutput highs) table cacheF entries)
    (seed : MasterSeed) (hcoord : GraphView.CoordinatesCorrect f (truncateHash parameterOutput) seed table)
    (index : Index) (κ : FTree) (leaf : FLeaf) (secret : Digest)
    (hmatch : Fors.LeafMatch f (truncateHash parameterOutput) index κ seed leaf secret)
    (hmem : Sum.inl (fleafInput (truncateHash parameterOutput) index κ leaf secret) ∈ entries) :
    FContactAt (truncateHash parameterOutput) table cacheF index κ leaf := by
  obtain ⟨hne, heq⟩ := hmatch
  have hcanon : Fors.leafValue f (truncateHash parameterOutput) index κ leaf
      (Completeness.forsSecretValue f (truncateHash parameterOutput) index κ seed leaf) =
        Completeness.forsLeafValue f (truncateHash parameterOutput) index κ seed leaf := by
    rw [Fors.leafValue_canonical, Completeness.forsNodeValue_zero]
  have hne' : secret ≠ table (.fors index κ leaf 0) := by
    rw [(hcoord.2 index κ leaf).1]
    exact hne
  refine ⟨secret, f (fleafInput (truncateHash parameterOutput) index κ leaf secret), hne',
    cached_read parameterOutput highs table cacheF f entries hagree hcached _ hmem
      (fleaf_not_row parameterOutput highs table index κ leaf secret hne'), ?_⟩
  rw [(hcoord.2 index κ leaf).2, ← hcanon, ← heq]
  simp only [fleafInput, Fors.leafValue, forsLeafHash, Completeness.eval_tweakableHash]

/-! ### The refined case analysis -/

attribute [local irreducible] ReferenceChoice.selection encodingAttemptLimit

/-- **Refined case analysis.** For any answer function consistent with the sample and agreeing
with the final cache on the run's queries, an accepted fresh forgery yields a cached first-order
hit, a WOTS event at a retained key, a FORS contact at a revealed leaf, two FORS contacts at one
instance, a near cover, or a cover of a cached, landed, unsigned digest. -/
theorem badA_of_accepted (hb : 0 < keptHeight topLayer) (parameterOutput : HashOutput) (fixed : HiddenGraph.Table)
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
    (hword : ∀ key : OtsKey, PrunedGraph.KeyActive (truncateHash parameterOutput) key.1 key.2.1 key.2.2 →
      ReferenceChoice.word f (truncateHash parameterOutput) key.1 key.2.1 key.2.2
        (SignatureWitness.keyMessageValue f (truncateHash parameterOutput) seed key) = preparedWord results key)
    (hagree : ∀ input, Sum.inl input ∈ entries →
      f input = finalFn (sampleModel parameterOutput highs) table cacheF input)
    (hcached : CachedQueries (sampleModel parameterOutput highs) table cacheF entries)
    (known : HiddenReveal.Knowledge Coordinate)
    (hknown : ∀ c v, known c = some v → knownOf (truncateHash parameterOutput) fixed c = some v ∨
      AboveWord (truncateHash parameterOutput) results c)
    (hguess : NoHiddenGuess (sampleModel parameterOutput highs) table known reveals entries)
    (forgery : Forgery) (log : QueryLog SigningSpec)
    (htrace : ∀ input ∈ SignatureWitness.trace f ⟨(sampleData parameterOutput fixed highs remaining).root,
      truncateHash parameterOutput⟩ forgery.message forgery.signature, Sum.inl input ∈ entries)
    (hgood : LogGood f (truncateHash parameterOutput) seed (sampleData parameterOutput fixed highs remaining steps)
      log reveals)
    (hsigned : SignedRevealed f (truncateHash parameterOutput) (sampleData parameterOutput fixed highs remaining steps)
      log reveals)
    (hverify : evalWithAnswerFn f (Concrete.verify ⟨(sampleData parameterOutput fixed highs remaining).root,
      truncateHash parameterOutput⟩ forgery.message forgery.signature : OracleComp HashSpec Bool) = true)
    (hvalid : SigningTranscript.Valid log) (hnotContains : ¬SigningTranscript.Contains log forgery) :
    badA parameterOutput fixed highs remaining results table
      (((some (forgery, log, true), reveals), entries), cacheF) := by
  -- first-order hits
  have hfirstFull : ∀ input ∈ SignatureWitness.trace f ⟨(sampleData parameterOutput fixed highs remaining).root,
      truncateHash parameterOutput⟩ forgery.message forgery.signature,
      truncateHash (f input) ∈ targets (truncateHash parameterOutput)
        (fullTable f (truncateHash parameterOutput) seed
          (labelsOf (materialT parameterOutput fixed highs remaining table)
            (answersT parameterOutput fixed highs remaining table))) input →
      ¬SecondOrderInput (truncateHash parameterOutput) results input → ¬ForsSigner.IsMsgInput input →
      badA parameterOutput fixed highs remaining results table
        (((some (forgery, log, true), reveals), entries), cacheF) := by
    intro input hinput hmem hnot hmsg
    left
    rw [hfull] at hmem
    exact cached_hitA parameterOutput fixed highs remaining table htable results cacheF f entries hagree hcached
      input (htrace input hinput) hmem hnot hmsg
  have hfirst : ∀ input ∈ SignatureWitness.trace f ⟨(sampleData parameterOutput fixed highs remaining).root,
      truncateHash parameterOutput⟩ forgery.message forgery.signature,
      truncateHash (f input) ∈ targets (truncateHash parameterOutput)
        (graphTable f (truncateHash parameterOutput) seed
          (labelsOf (materialT parameterOutput fixed highs remaining table)
            (answersT parameterOutput fixed highs remaining table))) input →
      ¬SecondOrderInput (truncateHash parameterOutput) results input → ¬ForsSigner.IsMsgInput input →
      badA parameterOutput fixed highs remaining results table
        (((some (forgery, log, true), reveals), entries), cacheF) :=
    fun input hinput hmem => hfirstFull input hinput (graph_targets_subset _ _ _ _ _ hmem)
  -- revealed chain values are at or above the word, so chain queries below it are not guesses
  have hreveals : ∀ key : OtsKey, PrunedGraph.KeyActive (truncateHash parameterOutput) key.1 key.2.1 key.2.2 →
      ∀ (chain : ChainIndex) (position : Digit),
      Coordinate.chain key.1 key.2.1 key.2.2 chain position ∈ reveals →
        (preparedWord results key chain).val ≤ position.val := by
    intro key hactive chain position h
    rw [← hword key hactive]
    exact revealed_chain_word f _ seed _ log reveals hgood hdata key.1 key.2.1 key.2.2 hactive chain position h
  have hbelow : ∀ key : OtsKey, PrunedGraph.KeyActive (truncateHash parameterOutput) key.1 key.2.1 key.2.2 →
      ∀ (chain : ChainIndex) (step : ChainStep) (payload : Digest),
      step.val < (preparedWord results key chain).val →
      Sum.inl (chainInput (truncateHash parameterOutput) key chain step payload) ∈ entries →
      payload ≠ table (.chain key.1 key.2.1 key.2.2 chain ⟨step.val, by have := step.isLt; omega⟩) ∧
      cacheF (chainInput (truncateHash parameterOutput) key chain step payload) =
        some (f (chainInput (truncateHash parameterOutput) key chain step payload)) := by
    intro key hactive chain step payload hlt hmem
    have hne := chain_below_ne parameterOutput fixed highs results known hknown table reveals entries hguess
      key hactive (hreveals key hactive) chain step payload hlt hmem
    exact ⟨hne, cached_read parameterOutput highs table cacheF f entries hagree hcached _ hmem
      (chain_not_row parameterOutput highs table key hactive chain step payload hne)⟩
  set pk : PublicKey := ⟨(sampleData parameterOutput fixed highs remaining).root,
    truncateHash parameterOutput⟩ with hpk
  rcases SignatureWitness.accepted_recovered_classification f pk seed forgery.message forgery.signature hb
      hdata.root hverify with
    ⟨counter, hchosen, hrec⟩ | ⟨j, -, htree⟩ | ⟨hland, lay, hwots⟩
  · -- the FORS part recovers the canonical key
    set digest := verificationDigest f pk forgery.message forgery.signature with hdigestDef
    set index := SignatureWitness.index f pk forgery.message forgery.signature with hindex
    set leaves := digestLeaves digest with hleavesDef
    have hindex' : index = digestIndex digest := rfl
    have hleafMem : ∀ κ, Sum.inl (fleafInput (truncateHash parameterOutput) index κ (leaves κ)
        (forgery.signature.fors κ).secret) ∈ entries := fun κ =>
      htrace _ ((SignatureWitness.verification_fors_run f pk forgery.message forgery.signature).bind_left _
        (Fors.leafInput_mem f _ index leaves forgery.signature.fors κ))
    have hcov : ∀ κ, Coordinate.fors index κ (leaves κ) 0 ∈ reveals →
        TreeCov (revealedSet reveals) (fullDigestView digest) κ := by
      intro κ h
      simp only [TreeCov, fullDigestView, revealedSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hindex', ← hleavesDef]
      exact h
    rcases hrec.fors_classification with hN | hR | hall
    · obtain ⟨input, hinput, hmem, hnot, hmsg⟩ := nodeException_hitA f (truncateHash parameterOutput) seed _ hcons
        index leaves forgery.signature.fors hN
      exact hfirst input ((SignatureWitness.verification_fors_run f pk forgery.message
        forgery.signature).bind_left _ hinput) hmem (hnot results) hmsg
    · obtain ⟨input, hinput, hmem, hnot, hmsg⟩ := rootsMatch_hitA f (truncateHash parameterOutput) seed _ hcons
        index leaves forgery.signature.fors hR
      exact hfirst input (SignatureWitness.verification_fors_run f pk forgery.message forgery.signature _ hinput)
        hmem (hnot results) hmsg
    -- the contacts of the leaf matches
    have hcontact : ∀ κ, Fors.LeafMatch f (truncateHash parameterOutput) index κ seed (leaves κ)
        (forgery.signature.fors κ).secret →
        FContactAt (truncateHash parameterOutput) table cacheF index κ (leaves κ) :=
      fun κ hm => leafMatch_contact parameterOutput highs table cacheF f entries hagree hcached seed hcoord
        index κ (leaves κ) _ hm (hleafMem κ)
    -- a canonical secret was queried, so it was revealed
    have hcanonRev : ∀ κ, (forgery.signature.fors κ).secret =
        Completeness.forsSecretValue f (truncateHash parameterOutput) index κ seed (leaves κ) →
        Coordinate.fors index κ (leaves κ) 0 ∈ reveals := by
      intro κ hval
      have hm := hleafMem κ
      rw [hval, ← (hcoord.2 index κ (leaves κ)).1] at hm
      exact queried_fleaf_revealedA parameterOutput fixed highs results known hknown table reveals entries
        hguess index κ (leaves κ) hm
    -- a contact at a revealed secret
    by_cases hrc : ∃ κ, Fors.LeafMatch f (truncateHash parameterOutput) index κ seed (leaves κ)
        (forgery.signature.fors κ).secret ∧ Coordinate.fors index κ (leaves κ) 0 ∈ reveals
    · obtain ⟨κ, hm, hrev⟩ := hrc
      exact Or.inr (Or.inr (Or.inl ⟨index, κ, leaves κ, hrev, hcontact κ hm⟩))
    push Not at hrc
    -- a signed pair would be canonical
    by_cases hsignedPair : ∃ entry ∈ log, ∃ honest, entry.2 = some honest ∧ entry.1 = forgery.message ∧
        honest.randomness = forgery.signature.randomness
    · exfalso
      obtain ⟨entry, hentry, honest, hhonest, hmessage, hrandomness⟩ := hsignedPair
      have hrevAll : ∀ κ, Coordinate.fors index κ (leaves κ) 0 ∈ reveals := by
        intro κ
        have h := SignedRevealed.fors_mem f hsigned entry hentry honest hhonest κ 0
        rw [hmessage, hrandomness] at h
        exact h
      have hopen : Fors.Opening f (truncateHash parameterOutput) index seed leaves forgery.signature.fors := by
        intro κ
        refine ⟨?_, (hall κ).1⟩
        rcases (hall κ).2 with hcan | hm
        · exact hcan
        · exact absurd (hrevAll κ) (hrc κ hm)
      obtain ⟨randomness, hlandR, hfinish⟩ := hgood.1 entry hentry honest hhonest
      rw [hmessage] at hlandR hfinish
      have heq := canonical_signed_eq f ⟨seed, 0, truncateHash parameterOutput,
        (sampleData parameterOutput fixed highs remaining).root⟩ forgery.message randomness
        forgery.signature honest hlandR hfinish hrandomness counter hchosen (hrec.canonical hopen)
      apply hnotContains
      exact ⟨entry, hentry, hmessage, by rw [hhonest, heq]⟩
    have hunsigned : ∀ entry ∈ log, ∀ signature, entry.2 = some signature →
        ¬(entry.1 = forgery.message ∧ signature.randomness = forgery.signature.randomness) :=
      fun entry hentry honest hhonest hpair => hsignedPair ⟨entry, hentry, honest, hhonest, hpair.1, hpair.2⟩
    have hdig := cachedDigest_eq parameterOutput highs table cacheF f entries hagree hcached _
      forgery.message forgery.signature htrace
    by_cases htwo : ∃ κ κ', κ ≠ κ' ∧
        Fors.LeafMatch f (truncateHash parameterOutput) index κ seed (leaves κ)
          (forgery.signature.fors κ).secret ∧
        Fors.LeafMatch f (truncateHash parameterOutput) index κ' seed (leaves κ')
          (forgery.signature.fors κ').secret
    · obtain ⟨κ, κ', hne, hm, hm'⟩ := htwo
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨index, κ, leaves κ, κ', leaves κ',
        fun h => hne (congrArg Prod.fst h), hcontact κ hm, hcontact κ' hm'⟩)))
    by_cases hone : ∃ κ, Fors.LeafMatch f (truncateHash parameterOutput) index κ seed (leaves κ)
        (forgery.signature.fors κ).secret
    · obtain ⟨κ, hm⟩ := hone
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨(forgery, log, true), rfl, Or.inl
        ⟨hvalid, _, hdig, hrec.1, hunsigned, κ, hcontact κ hm, fun κ' hne => ?_⟩⟩)))
      rcases (hall κ').2 with hcan | hm'
      · exact hcov κ' (hcanonRev κ' hcan)
      · exact (htwo ⟨κ', κ, hne, hm', hm⟩).elim
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨(forgery, log, true), rfl, Or.inr
        ⟨hvalid, _, hdig, hrec.1, hunsigned, fun κ => ?_⟩⟩)))
      rcases (hall κ).2 with hcan | hm
      · exact hcov κ (hcanonRev κ hcan)
      · exact (hone ⟨κ, hm⟩).elim
  · obtain ⟨input, hinput, hmem, hnot, hmsg⟩ := treeHit_hitA f (truncateHash parameterOutput) seed _ hcons hbound
      pk rfl forgery.message forgery.signature j htree
    exact hfirst input hinput hmem (hnot results) hmsg
  · generalize hidx : SignatureWitness.index f pk forgery.message forgery.signature = idx at hland hwots
    have hactive : PrunedGraph.KeyActive (truncateHash parameterOutput) lay (treeIndexAt idx lay)
        (leafIndexAt idx lay) := ⟨_, hland, rfl, rfl⟩
    have hwordK : SignatureWitness.chosenWord f (truncateHash parameterOutput) seed idx lay =
        preparedWord results (lay, treeIndexAt idx lay, leafIndexAt idx lay) := hword (lay, treeIndexAt idx lay, leafIndexAt idx lay) hactive
    unfold SignatureWitness.WotsException at hwots
    have hparam : pk.parameter = truncateHash parameterOutput := rfl
    simp only [hidx, hparam] at hwots
    rcases hwots with henc | hleafMatch | hchain
    · obtain ⟨message, counter, hlength, hexempt, hmem, hout⟩ := henc
      have hmsg := labelMessage_eq parameterOutput fixed highs remaining steps table f seed hdata
        (lay, treeIndexAt idx lay, leafIndexAt idx lay) hactive
      obtain ⟨input, hinput, hhit, hmsgE⟩ := encodingMatch_hit f (truncateHash parameterOutput) seed
        (labelsOf (materialT parameterOutput fixed highs remaining table)
          (answersT parameterOutput fixed highs remaining table)) (lay, treeIndexAt idx lay, leafIndexAt idx lay)
        [Wots.encodingInput (truncateHash parameterOutput) lay (treeIndexAt idx lay) (leafIndexAt idx lay)
          message counter]
        (by rw [hmsg]; exact ⟨message, counter, hlength, hexempt, List.mem_singleton_self _, hout⟩)
      rw [List.mem_singleton] at hinput
      subst hinput
      exact hfirstFull _ hmem hhit
        (not_secondOrder _ _ _ _ (fun _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)) hmsgE
    · obtain ⟨endpoints, hne, hmem, hout⟩ := hleafMatch
      obtain ⟨input, hinput, hhit, hmsgL⟩ := leafOutput_hit f (truncateHash parameterOutput) seed _ hcons _ _ _
        hactive
        [tweakableHashInput (truncateHash parameterOutput) (.leaf lay (treeIndexAt idx lay) (leafIndexAt idx lay))
          (leafPayload endpoints)]
        ⟨endpoints, hne, List.mem_singleton_self _, hout⟩
      rw [List.mem_singleton] at hinput
      subst hinput
      exact hfirst _ hmem hhit
        (not_secondOrder _ _ _ _ (fun _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)) hmsgL
    · have hfrontier : ∀ chain, Wots.frontier f (truncateHash parameterOutput) lay (treeIndexAt idx lay)
          (leafIndexAt idx lay) (SignatureWitness.chosenWord f (truncateHash parameterOutput) seed idx lay)
          (Completeness.otsSecret f (truncateHash parameterOutput) lay (treeIndexAt idx lay) (leafIndexAt idx lay)
            seed) chain =
          frontierValue results table (lay, treeIndexAt idx lay, leafIndexAt idx lay) chain := by
        intro chain
        unfold Wots.frontier frontierValue chainValue
        rw [hcoord.1 _ _ _ hactive chain, hwordK]
      have hcontactAt : ∀ chain, Chain.Contact f (truncateHash parameterOutput) lay (treeIndexAt idx lay)
          (leafIndexAt idx lay) chain
          (SignatureWitness.chosenWord f (truncateHash parameterOutput) seed idx lay chain)
          (Wots.frontier f (truncateHash parameterOutput) lay (treeIndexAt idx lay) (leafIndexAt idx lay)
            (SignatureWitness.chosenWord f (truncateHash parameterOutput) seed idx lay)
            (Completeness.otsSecret f (truncateHash parameterOutput) lay (treeIndexAt idx lay) (leafIndexAt idx lay)
              seed) chain)
          (SignatureWitness.trace f pk forgery.message forgery.signature) →
          ContactAt (truncateHash parameterOutput) results table cacheF (lay, treeIndexAt idx lay, leafIndexAt idx lay) chain := by
        rintro chain ⟨step, payload, hstep, hmem, hout⟩
        have hstep' : step.val + 1 = (preparedWord results (lay, treeIndexAt idx lay, leafIndexAt idx lay) chain).val := by
          rw [← hwordK]; exact hstep
        obtain ⟨hne, hc⟩ := hbelow (lay, treeIndexAt idx lay, leafIndexAt idx lay) hactive chain step payload (by omega) (htrace _ hmem)
        exact ⟨step, payload, _, hstep', hne, hc, hout.trans (hfrontier chain)⟩
      rcases hchain with ⟨chain, step, payload, hle, hmem, hhit⟩ |
        ⟨chain, first, second, payload, middle, hfs, hsw, hmem1, hmem2, hmid, hfront⟩ |
        ⟨left, right, hne, hcl, hcr⟩ |
        ⟨chain, ⟨message, counter, candidate, hlength, hmemE, hdecode, hneighbor⟩, hcontact⟩
      · obtain ⟨input, hinput, hhit', hmsgC⟩ := chainOutput_hit f (truncateHash parameterOutput) seed _ hcons _ _ _
          hactive
          [tweakableHashInput (truncateHash parameterOutput)
            (.chain lay (treeIndexAt idx lay) (leafIndexAt idx lay) chain step) (bytesLE 16 payload)]
          ⟨chain, step, payload, List.mem_singleton_self _, hhit⟩
        rw [List.mem_singleton] at hinput
        subst hinput
        have hle' : (preparedWord results (lay, treeIndexAt idx lay, leafIndexAt idx lay) chain).val ≤ step.val := by
          rw [← hwordK]; exact hle
        have hns : ¬SecondOrderInput (truncateHash parameterOutput) results
            (tweakableHashInput (truncateHash parameterOutput)
              (.chain lay (treeIndexAt idx lay) (leafIndexAt idx lay) chain step) (bytesLE 16 payload)) :=
          not_secondOrder_chain _ _ (lay, treeIndexAt idx lay, leafIndexAt idx lay) chain step payload ⟨hactive, hle'⟩
        exact hfirst _ hmem hhit' hns hmsgC
      · have hsw' : second.val + 1 = (preparedWord results (lay, treeIndexAt idx lay, leafIndexAt idx lay) chain).val := by
          rw [← hwordK]; exact hsw
        obtain ⟨-, hc1⟩ := hbelow (lay, treeIndexAt idx lay, leafIndexAt idx lay) hactive chain first payload (by omega) (htrace _ hmem1)
        obtain ⟨-, hc2⟩ := hbelow (lay, treeIndexAt idx lay, leafIndexAt idx lay) hactive chain second middle (by omega) (htrace _ hmem2)
        have hmid' : truncateHash (f (chainInput (truncateHash parameterOutput) (lay, treeIndexAt idx lay, leafIndexAt idx lay) chain first
          payload)) = middle := hmid
        refine Or.inr (Or.inl ⟨(lay, treeIndexAt idx lay, leafIndexAt idx lay), hactive, Or.inl ⟨chain, first, second, payload,
          f (chainInput (truncateHash parameterOutput) (lay, treeIndexAt idx lay, leafIndexAt idx lay) chain first payload),
          f (chainInput (truncateHash parameterOutput) (lay, treeIndexAt idx lay, leafIndexAt idx lay) chain second middle), hfs, hsw', hc1, ?_,
          hfront.trans (hfrontier chain)⟩⟩)
        rw [hmid']
        exact hc2
      · exact Or.inr (Or.inl ⟨(lay, treeIndexAt idx lay, leafIndexAt idx lay), hactive, Or.inr (Or.inr
          ⟨left, right, hne, hcontactAt left hcl, hcontactAt right hcr⟩)⟩)
      · have hmarker : MarkerAt (truncateHash parameterOutput) results cacheF (lay, treeIndexAt idx lay, leafIndexAt idx lay) chain :=
          ⟨message, counter, _, candidate, hlength,
            cached_read parameterOutput highs table cacheF f entries hagree hcached _ (htrace _ hmemE)
              (encoding_not_row parameterOutput highs table lay _ _ message counter),
            hdecode, by rw [← hwordK]; exact hneighbor⟩
        exact Or.inr (Or.inl ⟨(lay, treeIndexAt idx lay, leafIndexAt idx lay), hactive, Or.inr (Or.inl ⟨chain, hcontactAt chain hcontact, hmarker⟩)⟩)

/-! ### The win implication -/

/-! ### Exposed knowledge -/

section ExposeSupport

variable {ι : Type}
noncomputable local instance exposeSupportDecEq : DecidableEq ι := Classical.decEq _

/-- Sampling a known coordinate returns its value and keeps the knowledge. -/
theorem randomOracle_run_some (known : HiddenReveal.Knowledge ι) (c : ι) (value : Digest)
    (hc : known c = some value) (r : Digest × HiddenReveal.Knowledge ι)
    (hr : r ∈ support ((randomOracle (spec := ι →ₒ Digest) c).run known)) : r = (value, known) := by
  rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hr
  exact hr

/-- Sampling an unknown coordinate changes the knowledge only there. -/
theorem randomOracle_run_none (known : HiddenReveal.Knowledge ι) (c : ι) (hc : known c = none)
    (r : Digest × HiddenReveal.Knowledge ι)
    (hr : r ∈ support ((randomOracle (spec := ι →ₒ Digest) c).run known)) :
    ∀ c', c' ≠ c → r.2 c' = known c' := by
  rw [QueryImpl.withCaching_run_none _ hc, support_map] at hr
  obtain ⟨value, _, rfl⟩ := hr
  intro c' hne
  exact QueryCache.cacheQuery_of_ne _ _ hne

/-- Exposing a list of coordinates keeps the base knowledge and adds only listed coordinates. -/
theorem exposeR_known_support (P : ι → Prop) :
    ∀ (cs : List ι) (base known k : HiddenReveal.Knowledge ι),
      (∀ c ∈ cs, P c) →
      (∀ c v, base c = some v → known c = some v) →
      (∀ c v, known c = some v → base c = some v ∨ P c) →
      k ∈ support (exposeR cs known) →
      (∀ c v, base c = some v → k c = some v) ∧ (∀ c v, k c = some v → base c = some v ∨ P c)
  | [], base, known, k, _, h1, h2, hk => by
      rw [exposeR, support_pure, Set.mem_singleton_iff] at hk
      subst hk
      exact ⟨h1, h2⟩
  | c :: cs, base, known, k, hP, h1, h2, hk => by
      rw [exposeR, mem_support_bind_iff] at hk
      obtain ⟨r, hr, hk⟩ := hk
      have hrest : ∀ c' ∈ cs, P c' := fun c' hc' => hP c' (List.mem_cons_of_mem _ hc')
      cases hc : known c with
      | none =>
          have hr' := randomOracle_run_none known c hc r hr
          refine exposeR_known_support P cs base r.2 k hrest (fun c' v hv => ?_) (fun c' v hv => ?_) hk
          · have hne : c' ≠ c := by
              rintro rfl
              rw [h1 c' v hv] at hc
              cases hc
            rw [hr' c' hne]
            exact h1 c' v hv
          · by_cases hne : c' = c
            · subst hne
              exact Or.inr (hP c' List.mem_cons_self)
            · rw [hr' c' hne] at hv
              exact h2 c' v hv
      | some value =>
          have hr' := randomOracle_run_some known c value hc r hr
          subst hr'
          exact exposeR_known_support P cs base known k hrest h1 h2 hk

end ExposeSupport

/-- **The above-word exposure satisfies the knowledge hypotheses.** -/
theorem expose_known_support (parameter : PublicParameter) (fixed : HiddenGraph.Table)
    (results : OtsKey → Option (Counter × Encoding)) (k : HiddenReveal.Knowledge Coordinate)
    (hk : k ∈ support (exposeR (aboveList parameter results) (knownOf parameter fixed))) :
    (∀ c v, knownOf parameter fixed c = some v → k c = some v) ∧
      (∀ c v, k c = some v → knownOf parameter fixed c = some v ∨ AboveWord parameter results c) :=
  exposeR_known_support _ _ _ _ k (fun _ hc => mem_aboveList.mp hc) (fun _ _ h => h)
    (fun _ _ h => Or.inl h) hk

/-- The refined bad event of a finished run with a valid transcript, as the bounds on FORS contacts
require. -/
def badAV (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (results : OtsKey → Option (Counter × Encoding)) (table : Coordinate → Digest)
    (v : ((Option HiddenBridge.Outcome × List Coordinate) × List (HiddenCost.Entry HashInput)) × QueryCache HashSpec) :
    Prop :=
  badA parameterOutput fixed highs remaining results table v ∧
    ∃ outcome, v.1.1.1 = some outcome ∧ SigningTranscript.Valid outcome.2.1

end FORS.Security.HiddenBridge
end

end

-- FORS/SmallBudget/Linear/Start.lean
section

@[expose] public section

/-! **The linear potential on the small-budget route: the sample's setting.** The targeting,
context and payoff of the linear potential for the sample's comparison, started from the prepared
cache and the above-word exposure, and the start: the invariant holds and the potential with total
budget `q` is `ρ q / 2^128`. The payoff counts a hit of the first-order targeting (a correct guess,
a decided first-order hit, or a debt completed by the remaining table), the WOTS events and the
FORS contact events against the completed table. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge HiddenCost HiddenReveal EncodingCode

attribute [local instance] Classical.propDecidable

/-- Exposing a list of coordinates keeps the known ones and exposes every listed one. -/
theorem exposeR_known : ∀ (cs : List Coordinate) (known k : Knowledge Coordinate),
    k ∈ support (exposeR cs known) →
      (∀ c v, known c = some v → k c = some v) ∧ ∀ c ∈ cs, k c ≠ none
  | [], known, k, hk => by
      rw [exposeR, support_pure, Set.mem_singleton_iff] at hk
      subst hk
      exact ⟨fun _ _ h => h, fun _ h => absurd h List.not_mem_nil⟩
  | c :: cs, known, k, hk => by
      rw [exposeR, mem_support_bind_iff] at hk
      obtain ⟨r, hr, hk⟩ := hk
      obtain ⟨ih1, ih2⟩ := exposeR_known cs r.2 k hk
      cases hc : known c with
      | some v₀ =>
          have hr' := randomOracle_run_some known c v₀ hc r hr
          subst hr'
          refine ⟨ih1, fun c' hc' => ?_⟩
          rcases List.mem_cons.1 hc' with rfl | hc'
          · rw [ih1 _ v₀ hc]
            simp
          · exact ih2 c' hc'
      | none =>
          have hr' := randomOracle_run_none known c hc r hr
          have hself : r.2 c = some r.1 := by
            rw [HiddenDebt.randomOracle_known_support known c r hr]
            simp
          refine ⟨fun c' v h => ih1 c' v ?_, fun c' hc' => ?_⟩
          · have hne : c' ≠ c := by
              rintro rfl
              rw [hc] at h
              cases h
            rw [hr' c' hne]
            exact h
          · rcases List.mem_cons.1 hc' with rfl | hc'
            · rw [ih1 _ _ hself]
              simp
            · exact ih2 c' hc'

/-- The first-order targeting of the small-budget route: the sample's targets, removed at
second-order inputs. -/
noncomputable def targetingA (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (results : OtsKey → Option (Counter × Encoding)) :
    Targeting HashInput HashOutput Coordinate where
  trunc := truncateHash
  kind x := if SecondOrderInput (truncateHash parameterOutput) results x then .none
    else sampleKind parameterOutput fixed highs remaining results x
  digest := ForsSigner.IsMsgInput

/-- The data of the potential for one sample, preparation and exposure. -/
noncomputable def ctxA (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (known : Knowledge Coordinate) (ρ : ℝ) : Ctx where
  p := truncateHash parameterOutput
  R := prepared.1
  initial := prepared.2
  F c := (known c).getD 0
  tg := targetingA parameterOutput fixed highs remaining prepared.1
  ρ := ρ
  trunc_eq := rfl

/-- The payoff of the small-budget route. -/
noncomputable def payoffA (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (known : Knowledge Coordinate) (ρ : ℝ) : (Coordinate → Digest) → St → ℝ≥0∞ :=
  (ctxA parameterOutput fixed highs remaining prepared known ρ).payoff

section Sample

variable (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
  (known : Knowledge Coordinate) (ρ : ℝ)

theorem ctxA_sec : ∀ x, SecondOrderInput (ctxA parameterOutput fixed highs remaining prepared known ρ).p
    (ctxA parameterOutput fixed highs remaining prepared known ρ).R x →
    (ctxA parameterOutput fixed highs remaining prepared known ρ).tg.kind x = .none := by
  intro x hx
  exact ite_eq_left hx

theorem ctxA_msg : ∀ x, ForsSigner.IsMsgInput x →
    (ctxA parameterOutput fixed highs remaining prepared known ρ).tg.kind x = .none := by
  intro x hx
  change (if SecondOrderInput (truncateHash parameterOutput) prepared.1 x then _ else _) = _
  split_ifs
  · rfl
  · exact sampleTargeting_msg parameterOutput fixed highs remaining prepared.1 x hx

theorem fr_start (K : Ctx) (known' : Knowledge Coordinate) (x : HashInput) (u : HashOutput) :
    ¬K.Fr (DebtState.start K.initial known') x u := by
  rintro ⟨h1, h2⟩
  change K.initial x = some u at h1
  rw [h1] at h2
  cases h2

theorem inv_start (hknown : known ∈ support (exposeR (aboveList (truncateHash parameterOutput) prepared.1)
      (knownOf (truncateHash parameterOutput) fixed))) :
    (ctxA parameterOutput fixed highs remaining prepared known ρ).Inv (DebtState.start prepared.2 known) where
  prepared := fun _ _ h => h
  anchored c hc := by
    obtain ⟨-, hlist⟩ := exposeR_known _ _ _ hknown
    have hne : known c ≠ none := hlist c (mem_aboveList.2 hc)
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hne
    change known c = some ((known c).getD 0)
    rw [hv]
    rfl
  guessed x u q hfr := absurd hfr (fr_start _ known x u)

end Sample

/-- The potential at the start: the plain rate of the whole budget. -/
theorem pot_start (K : Ctx) (known : Knowledge Coordinate) (_hρ : 0 ≤ K.ρ) (total : ℕ) :
    K.pot total (DebtState.start K.initial known) = ENNReal.ofReal (K.ρ * total / 2 ^ 128) := by
  have hfr : ∀ x u, ¬K.Fr (DebtState.start K.initial known) x u := fun x u => fr_start K known x u
  have hCB : ∀ l i, K.ContactB (DebtState.start K.initial known) l i = ∅ := fun l i => by
    ext v
    simp only [Ctx.ContactB, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, u, -, h, -⟩
    exact hfr x u h
  have hMk : ∀ l i, ¬K.Marker (DebtState.start K.initial known) l i := fun l i ⟨_, _, u, _, h, _⟩ => hfr _ u h
  have hcw : ∀ f, K.cw (DebtState.start K.initial known) f = 0 := fun f =>
    K.cw_of_not_fe fun ⟨u, h⟩ => hfr _ u h
  have hBL : ∀ l, ¬K.BadLeaf (DebtState.start K.initial known) l := by
    intro l
    rintro (⟨i, hne⟩ | ⟨i, -, hm⟩ | ⟨i, -, -, hne, -⟩)
    · rw [hCB] at hne
      simp at hne
    · exact hMk l i hm
    · rw [hCB] at hne
      simp at hne
  have hdone : K.done (DebtState.start K.initial known) = 0 := by
    unfold Ctx.done
    rw [ite_eq_right]
    rintro (hr | ⟨l, -, hb⟩)
    · rcases hr with ⟨input, output, value, hcache, hinitial, -⟩ | ⟨c, v, -, hv⟩
      · change K.initial input = some output at hcache
        rw [hcache] at hinitial
        cases hinitial
      · rw [debts_start] at hv
        exact hv
    · exact hBL l hb
  have hpend : K.pend (DebtState.start K.initial known) = 0 := by
    unfold Ctx.pend
    refine Finset.sum_eq_zero fun c _ => ?_
    split_ifs
    · rw [debts_start]
      simp
    · rfl
  have hUA : K.UAset (DebtState.start K.initial known) = ∅ := by
    ext x
    simp only [Ctx.UAset, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨l, i, u, -, -, h, -⟩
    exact hfr x u h
  have hrate : K.rate (DebtState.start K.initial known) = ENNReal.ofReal K.ρ := by
    have hA : ¬K.Armed (DebtState.start K.initial known) := by
      rintro ⟨l, -, -, ⟨i, hm⟩ | ⟨i, hne⟩⟩
      · exact hMk l i hm
      · rw [hCB] at hne
        simp at hne
    have hC : K.contactCount (DebtState.start K.initial known) = 0 := by
      unfold Ctx.contactCount Ctx.leafCount
      refine Finset.sum_eq_zero fun l _ => ?_
      split_ifs
      · rfl
      · simp [hCB]
      · rfl
    have hKF : K.kf (DebtState.start K.initial known) = 0 := by
      unfold Ctx.kf
      simp [hcw]
    unfold Ctx.rate Ctx.vrate
    rw [ite_eq_right hA, hC, hKF, mul_zero, add_zero, add_zero]
  have hlat : K.latent (DebtState.start K.initial known) = 0 := by
    unfold Ctx.latent Ctx.ng Ctx.pp
    simp [hcw]
  have hmain : K.pot total (DebtState.start K.initial known) = (total : ℝ≥0∞) * ν * ENNReal.ofReal K.ρ := by
    unfold Ctx.pot
    rw [hdone, hpend, hlat, hUA, hrate, Set.encard_empty, ENat.toENNReal_zero, mul_zero, add_zero, zero_add, zero_add,
      zero_add]
  rw [hmain, budget_ofReal, ← ENNReal.ofReal_mul (by positivity),
    show (total : ℝ) / 2 ^ 128 * K.ρ = K.ρ * total / 2 ^ 128 by ring]

end FORS.Security.PotentialA
end

end

-- FORS/SmallBudget/Linear/HonestFrom.lean
section

@[expose] public section

/-! Honest reads of a class from a prepared state. `HonestWith P` asks every honest read along
every answer to be of the class `P`; an honest search that stops at its first success then fails
it at the trials past it, which no run from a prepared state reaches. `HonestWithFrom` asks it
only along the answers a prepared state gives (`AllowedAnswer`), and the small route's linear
potential holds under it: an unparsed honest read of a prepared input is answered from the
cache. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R] {H : Type} [HonestInputs H D]
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

/-- Every honest read the computation can reach from a prepared state stands for a raw input of
the class `P`. -/
def HonestWithFrom (P : D → Prop) {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) : Prop :=
  OracleComp.construct (fun _ => True)
    (fun input _ next =>
      (∀ honest, input = .inr (.inr honest) → P (HonestInputs.toInput honest)) ∧
        ∀ value, AllowedAnswer initial input value → next value)
    computation

omit [Fintype ι] [SampleableType R] in
theorem honestWithFrom_pure (P : D → Prop) {α : Type} (value : α) :
    HonestWithFrom (R := R) (ι := ι) (H := H) initial P (pure value : OracleComp (SourceCostSpec D R ι H) α) :=
  trivial

omit [Fintype ι] [SampleableType R] in
theorem honestWithFrom_query_bind (P : D → Prop) {α : Type} (input : (SourceCostSpec D R ι H).Domain)
    (next : (SourceCostSpec D R ι H).Range input → OracleComp (SourceCostSpec D R ι H) α) :
    HonestWithFrom initial P (liftM ((SourceCostSpec D R ι H).query input) >>= next) ↔
      (∀ honest, input = .inr (.inr honest) → P (HonestInputs.toInput honest)) ∧
        ∀ value, AllowedAnswer initial input value → HonestWithFrom initial P (next value) :=
  Iff.rfl

omit [Fintype ι] [SampleableType R] in
theorem honestWithFrom_bind (P : D → Prop) {α β : Type} {first : OracleComp (SourceCostSpec D R ι H) α}
    {next : α → OracleComp (SourceCostSpec D R ι H) β} (hfirst : HonestWithFrom initial P first)
    (hnext : ∀ value, HonestWithFrom initial P (next value)) : HonestWithFrom initial P (first >>= next) := by
  induction first using OracleComp.inductionOn with
  | pure value => simpa only [pure_bind] using hnext value
  | query_bind input rest ih =>
      rw [bind_assoc, honestWithFrom_query_bind]
      obtain ⟨hin, hrest⟩ := (honestWithFrom_query_bind initial P input rest).1 hfirst
      exact ⟨hin, fun value hv => ih value (hrest value hv)⟩

omit [Fintype ι] [SampleableType R] in
theorem honestWithFrom_mono {P Q : D → Prop} (hPQ : ∀ x, P x → Q x) {α : Type}
    {computation : OracleComp (SourceCostSpec D R ι H) α} (h : HonestWithFrom initial P computation) :
    HonestWithFrom initial Q computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact honestWithFrom_pure initial Q value
  | query_bind input next ih =>
      obtain ⟨hin, hrest⟩ := (honestWithFrom_query_bind initial P input next).1 h
      exact (honestWithFrom_query_bind initial Q input next).2
        ⟨fun honest he => hPQ _ (hin honest he), fun value hv => ih value (hrest value hv)⟩

omit [Fintype ι] in
/-- From a prepared state, a step answers every unparsed honest read with its prepared answer. -/
theorem allowed_of_prepared (input : (SourceCostSpec D R ι H).Domain) (state : DebtState D R ι)
    (hprepared : Prepared initial state)
    (hunparsed : ∀ honest, input = .inr (.inr honest) → model.parse (HonestInputs.toInput honest) = none) :
    ∀ result ∈ support (costStep model input state), AllowedAnswer initial input result.1 := by
  intro result hresult
  rcases input with (draw | bytes) | (amount | honest)
  · trivial
  · trivial
  · trivial
  · intro output hout
    rw [costStep_honest, costStep_inl, lazyStep_unparsed model _ state (hunparsed honest rfl),
      readOutside_cached _ state output (hprepared _ output hout), support_pure, Set.mem_singleton_iff] at hresult
    rw [hresult]

/-- **Linear potential with two payments on the interpreter, honest reads of a class `P` from a
prepared state.** The honest reads are constrained only along the
answers a prepared state gives; the class is unparsed and the invariant keeps the state
prepared. -/
theorem interp_potential2 {α : Type} (P : D → Prop) (hP : ∀ x, P x → model.parse x = none)
    (IsFleaf : D → Prop) (Inv : DebtState D R ι → Prop) (hprep : ∀ state, Inv state → Prepared initial state)
    (Φ : ℕ → DebtState D R ι → ℝ≥0∞) (payoff : (ι → Digest) → DebtState D R ι → ℝ≥0∞) (pay pay2 : ℝ≥0∞)
    (hfinal : ∀ budget state, Inv state → endValue payoff state ≤ Φ budget state)
    (hstep : ∀ (input : (SourceCostSpec D R ι H).Domain) budget state, Inv state → sourceCost input ≤ budget →
      (∀ honest, input = .inr (.inr honest) → P (HonestInputs.toInput honest)) →
      ∑' result, Pr{let x ← costStep model input state}[x = result] * Φ (budget - sourceCost input) result.2 +
        pay * digestCount tg (recorded input) + pay2 * fleafCount IsFleaf (recorded input) ≤ Φ budget state)
    (hinv : ∀ (input : (SourceCostSpec D R ι H).Domain) state, Inv state →
      (∀ honest, input = .inr (.inr honest) → P (HonestInputs.toInput honest)) →
      ∀ result ∈ support (costStep model input state), Inv result.2)
    (computation : OracleComp (SourceCostSpec D R ι H) α) (hhonest : HonestWithFrom initial P computation) :
    ∀ budget state, Inv state →
      ∑' out, Pr{let x ← interp tg initial model computation budget state}[x = out] *
        (endValue payoff out.2 + pay * digestCount tg out.1.2.2.1 + pay2 * fleafCount IsFleaf out.1.2.2.1) ≤
          Φ budget state := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget state hstate
      rw [interp_pure, OracleComp.tsum_prEvent_pure_mul]
      simpa [digestCount, fleafCount] using hfinal budget state hstate
  | query_bind input next ih =>
      intro budget state hstate
      obtain ⟨hin, hrest⟩ := (honestWithFrom_query_bind initial P input next).1 hhonest
      rw [interp_query_bind]
      split_ifs with hcost
      · rw [OracleComp.tsum_prEvent_bind_mul]
        set c : ℝ≥0∞ := pay * digestCount tg (recorded input) + pay2 * fleafCount IsFleaf (recorded input)
          with hc
        calc ∑' result, Pr{let x ← costStep model input state}[x = result] *
              ∑' out, Pr{let x ← ((fun out => ((out.1.1, revealed input ++ out.1.2.1,
                  recorded input ++ out.1.2.2.1, touch tg initial state input ++ out.1.2.2.2), out.2)) <$>
                interp tg initial model (next result.1) (budget - sourceCost input) result.2)}[x = out] *
                (endValue payoff out.2 + pay * digestCount tg out.1.2.2.1 + pay2 * fleafCount IsFleaf out.1.2.2.1)
            ≤ ∑' result, Pr{let x ← costStep model input state}[x = result] *
                (Φ (budget - sourceCost input) result.2 + c) := by
              refine tsum_le_tsum fun result => ?_
              by_cases hr : result ∈ support (costStep model input state)
              · refine mul_le_mul_right ?_ _
                have hallowed := allowed_of_prepared initial model input state (hprep state hstate)
                  (fun honest he => hP _ (hin honest he)) result hr
                rw [OracleComp.tsum_prEvent_map_mul]
                simp only [digestCount_append, fleafCount_append, Nat.cast_add]
                calc ∑' out, Pr{let x ← (interp tg initial model (next result.1) (budget - sourceCost input)
                        result.2)}[x = out] *
                      (endValue payoff out.2 + pay * ((digestCount tg (recorded input) : ℝ≥0∞) +
                        digestCount tg out.1.2.2.1) + pay2 * ((fleafCount IsFleaf (recorded input) : ℝ≥0∞) +
                        fleafCount IsFleaf out.1.2.2.1))
                    = ∑' out, Pr{let x ← (interp tg initial model (next result.1) (budget - sourceCost input)
                          result.2)}[x = out] *
                        (endValue payoff out.2 + pay * digestCount tg out.1.2.2.1 +
                          pay2 * fleafCount IsFleaf out.1.2.2.1) +
                      (∑' out, Pr{let x ← (interp tg initial model (next result.1)
                        (budget - sourceCost input) result.2)}[x = out]) * c := by
                      rw [← ENNReal.tsum_mul_right, ← tsum_add]
                      refine tsum_congr fun out => ?_
                      rw [hc]
                      ring
                  _ ≤ Φ (budget - sourceCost input) result.2 + 1 * c :=
                      add_le_add (ih result.1 (hrest result.1 hallowed) _ _ (hinv input state hstate hin result hr))
                        (mul_le_mul' (OracleComp.tsum_prEvent_le_one _) le_rfl)
                  _ = _ := by rw [one_mul]
              · rw [(prEvent_eq_zero_of_not_mem_support _) hr, zero_mul, zero_mul]
          _ = ∑' result, Pr{let x ← costStep model input state}[x = result] * Φ (budget - sourceCost input) result.2 +
                (∑' result, Pr{let x ← costStep model input state}[x = result]) * c := by
              rw [← ENNReal.tsum_mul_right, ← tsum_add]
              refine tsum_congr fun result => ?_
              ring
          _ ≤ ∑' result, Pr{let x ← costStep model input state}[x = result] * Φ (budget - sourceCost input) result.2 +
                1 * c := add_le_add le_rfl (mul_le_mul' (OracleComp.tsum_prEvent_le_one _) le_rfl)
          _ ≤ _ := by
              rw [one_mul, hc, ← add_assoc]
              exact hstep input budget state hstate hcost hin
      · rw [OracleComp.tsum_prEvent_pure_mul]
        simpa [digestCount, fleafCount] using hfinal budget state hstate

end FORS.Security.HiddenDebt

namespace FORS.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge HiddenCost HiddenReveal EncodingCode

attribute [local instance] Classical.propDecidable

section Sample

variable (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
  (known : Knowledge Coordinate) (ρ : ℝ)

/-- **Linear potential on the small-budget route, honest reads of the route's class from a
prepared state.** `SmallHonest` is asked only of the honest reads a run
from the prepared cache reaches (`HonestWithFrom`), which an honest search past its found counter
satisfies. -/
theorem smallRoute_potentialHFrom {H : Type} [HonestInputs H HashInput]
    (hknown : known ∈ support (exposeR (aboveList (truncateHash parameterOutput) prepared.1)
      (knownOf (truncateHash parameterOutput) fixed)))
    (tg : Targeting HashInput HashOutput Coordinate) (hdigest : tg.digest = ForsSigner.IsMsgInput)
    (total : ℕ) (hN : Numeric ρ ((total : ℝ) / 2 ^ 128))
    {α : Type} (comp : OracleComp (SourceCostSpec HashInput HashOutput Coordinate H) α)
    (hhonest : HonestWithFrom prepared.2 (SmallHonest parameterOutput highs prepared) comp) :
    ∑' out, Pr{let x ← (interp tg prepared.2 (sampleModel parameterOutput highs) comp total
        (DebtState.start prepared.2 known))}[x = out] *
      (endValue (payoffA parameterOutput fixed highs remaining prepared known ρ) out.2 +
        ENNReal.ofReal (ρ / 2 ^ 128) * digestCount tg out.1.2.2.1 +
        ENNReal.ofReal ((ρ - 1 - (total : ℝ) / 2 ^ 128) / 2 ^ 128) *
          fleafCount (IsFleafIn (truncateHash parameterOutput)) out.1.2.2.1) ≤
      ENNReal.ofReal (ρ * total / 2 ^ 128) := by
  set K := ctxA parameterOutput fixed highs remaining prepared known ρ with hK
  have hMp : (sampleModel parameterOutput highs).parse = HiddenGraph.parse K.p (candidateActive K.p) :=
    sampleModel_parse parameterOutput highs
  have hMi := sampleModel_incoming parameterOutput highs
  have hMo := sampleModel_outgoing parameterOutput highs
  have h := interp_potential2 tg prepared.2 (sampleModel parameterOutput highs)
    (SmallHonest parameterOutput highs prepared) (fun _ hx => hx.1) (IsFleafIn K.p) K.Inv
    (fun _ hs => hs.prepared)
    (K.potCap total) K.payoff (ENNReal.ofReal (K.ρ / 2 ^ 128))
    (ENNReal.ofReal ((K.ρ - 1 - (total : ℝ) / 2 ^ 128) / 2 ^ 128))
    (fun budget state _ => K.endValue_le_cap total budget state)
    (fun input budget state hinv hcost hgood => K.stepFH (sampleModel parameterOutput highs) hMp hMi hMo tg
      hdigest hN (ctxA_sec parameterOutput fixed highs remaining prepared known ρ)
      (ctxA_msg parameterOutput fixed highs remaining prepared known ρ) input budget state hinv hcost hgood)
    (fun input state hinv hgood => K.inv_stepH (sampleModel parameterOutput highs) hMp hMi input state hinv
      fun honest he => (hgood honest he).1)
    comp hhonest total (DebtState.start prepared.2 known)
    (inv_start parameterOutput fixed highs remaining prepared known ρ hknown)
  refine h.trans (le_of_eq ?_)
  unfold Ctx.potCap
  rw [ite_eq_left le_rfl]
  exact pot_start K known (show (0 : ℝ) ≤ ρ by linarith [hN.low]) total

end Sample

end FORS.Security.PotentialA
end

end

-- FORS/SmallBudget/Linear/HonestSignerFrom.lean
section

@[expose] public section

/-! The honest signer meets the small route's honest-read class from the prepared cache. Its
reads are message-digest inputs and prepared WOTS+C trials (`GraphView.SignerReadsGood`);
`HonestGood` at a targeting that leaves exactly the message-digest inputs untargeted is the small
route's class, so the signer's `HonestOkFrom` there is its `HonestWithFrom (SmallHonest …)`. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge HiddenCost HiddenReveal GraphView

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- A targeting whose untargeted inputs are exactly the message-digest inputs. -/
noncomputable def msgTargeting (tg : Targeting HashInput HashOutput Coordinate) :
    Targeting HashInput HashOutput Coordinate where
  trunc := tg.trunc
  kind := fun x => if ForsSigner.IsMsgInput x then .none else .fixed default
  digest := tg.digest

theorem msgTargeting_kind_none {tg : Targeting HashInput HashOutput Coordinate} {x : HashInput} :
    (msgTargeting tg).kind x = .none ↔ ForsSigner.IsMsgInput x := by
  unfold msgTargeting
  by_cases hx : ForsSigner.IsMsgInput x <;> simp [hx]

section Sample

variable (parameterOutput : HashOutput) (highs : CoordinateHighs)
  (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)

/-- `HonestOkFrom` at `msgTargeting` is `HonestWithFrom` of the small route's class. -/
theorem honestWithFrom_small_of_honestOkFrom (tg : Targeting HashInput HashOutput Coordinate) {H : Type}
    [HonestInputs H HashInput] {α : Type} {comp : OracleComp (SourceCostSpec HashInput HashOutput Coordinate H) α}
    (h : HonestOkFrom (msgTargeting tg) prepared.2 (sampleModel parameterOutput highs) comp) :
    HonestWithFrom prepared.2 (SmallHonest parameterOutput highs prepared) comp :=
  honestWithFrom_mono prepared.2 (P := HonestGood (msgTargeting tg) prepared.2 (sampleModel parameterOutput highs))
    (fun _ hx => ⟨hx.1, hx.2.imp id msgTargeting_kind_none.1⟩) h

/-- The signer's reads are good at `msgTargeting` when message-digest inputs and trials are unparsed
and every key's counter search is prepared. -/
theorem signerReadsGood_msg (tg : Targeting HashInput HashOutput Coordinate) (parameter : PublicParameter)
    (data : PublicData)
    (hdigest : ∀ parameter' root message randomness call,
      (sampleModel parameterOutput highs).parse (messageDigestInput parameter' root message randomness call) = none)
    (htrial : ∀ lay tree leaf message start,
      (sampleModel parameterOutput highs).parse (trialInput parameter lay tree leaf message start) = none)
    (hsearch : ∀ lay tree leaf, SearchCached prepared.2 parameter lay tree leaf (data.keyMessage lay tree leaf)
      encodingAttemptLimit 0) :
    SignerReadsGood (msgTargeting tg) prepared.2 (sampleModel parameterOutput highs) parameter data :=
  ⟨fun parameter' root message randomness call => ⟨hdigest parameter' root message randomness call,
      Or.inr (msgTargeting_kind_none.2 ⟨parameter', root, message, randomness, call, rfl⟩)⟩,
    htrial, hsearch⟩

/-- **The honest signer reads the small route's class from the prepared cache.** -/
theorem honestWithFrom_small_signCostSourceH (tg : Targeting HashInput HashOutput Coordinate)
    (parameter : PublicParameter) (data : PublicData)
    (hgood : SignerReadsGood (msgTargeting tg) prepared.2 (sampleModel parameterOutput highs) parameter data)
    (message : Message) :
    HonestWithFrom prepared.2 (SmallHonest parameterOutput highs prepared) (signCostSourceH parameter data message) :=
  honestWithFrom_small_of_honestOkFrom parameterOutput highs prepared tg
    (honestOkFrom_signCostSourceH (msgTargeting tg) prepared.2 (sampleModel parameterOutput highs) parameter data
      hgood message)

/-- **The sampled signer's reads are good at `msgTargeting`** for every prepared cache. -/
theorem signerReadsGood_sample (tg : Targeting HashInput HashOutput Coordinate) (fixed : HiddenGraph.Table)
    (remaining : RemainingOutputs) (hprepared : prepared ∈ support (preparation parameterOutput fixed highs remaining)) :
    SignerReadsGood (msgTargeting tg) prepared.2 (sampleModel parameterOutput highs) (truncateHash parameterOutput)
      (sampleData parameterOutput fixed highs remaining) :=
  signerReadsGood_msg parameterOutput highs prepared tg _ _
    (fun parameter' root message randomness call => by
      rw [sampleModel_parse]
      exact parse_msg_none _ _ _ ⟨parameter', root, message, randomness, call, rfl⟩)
    (fun lay tree leaf message start => by
      rw [sampleModel_parse, trialInput, parse_tweakable_none _ _ _ _
        (fun address => by cases address <;> simp [Address.position, Position.domain]) (by trivial)])
    (searchCached_preparation parameterOutput fixed highs remaining prepared hprepared)

end Sample

end FORS.Security.PotentialA
end

end
