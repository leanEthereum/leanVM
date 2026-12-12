module

public import LeanSphincs.Proof.Classification.RefinedEvents
public import LeanSphincs.Proof.Classification.SignedReveals
public import LeanSphincs.Proof.Classification.RecoveredFors
public import LeanSphincs.Proof.LazyRun.PreparedRun

@[expose] public section

/-! Deterministic core of the refined classification: a winning non-stopped run of the rich program,
started from knowledge that also exposes the chain values at and above the prepared word of every
retained key, yields a cached first-order hit or one of the paired events of `badA`. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenBridge

variable [Params]

open Concrete Completeness _root_.leanSphincs.Security.Graph GraphCorrectness TargetAssignment HiddenGraph Assembly SeedModel Reduce Eager

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable


/-! ### First-order inputs -/

theorem secondOrder_tweakable {parameter : PublicParameter} {results : OtsKey → Option (Counter × Encoding)}
    {domain : HashDomain} {payload : HashInput}
    (h : SecondOrderInput parameter results (tweakableHashInput parameter domain payload)) :
    (∃ lay tree leaf chain step, domain = .chain lay tree leaf chain step ∧
      ¬(PrunedGraph.KeyActive lay tree leaf ∧
        (preparedWord results (lay, tree, leaf) chain).val ≤ step.val)) ∨
    ∃ index κ leaf, domain = .forsLeaf index κ leaf := by
  rcases h with ⟨lay, tree, leaf, chain, step, payload', heq, hnot⟩ | ⟨index, κ, leaf, payload', heq⟩
  · have hf := (tweakableInput_injective heq).1
    left
    refine ⟨lay, tree, leaf, chain, step, ?_, hnot⟩
    cases domain with
    | chain => exact hashFields_injective trivial trivial hf
    | _ => simp [hashDomainFields, instanceFields, treeFields] at hf
  · unfold fleafInput at heq
    have hf := (tweakableInput_injective heq).1
    right
    refine ⟨index, κ, leaf, ?_⟩
    cases domain with
    | forsLeaf => exact hashFields_injective trivial trivial hf
    | forsNode => exact (forsLeaf_ne_forsNode _ _ _ _ _ _ _ hf.symm).elim
    | _ => simp [hashDomainFields, instanceFields, treeFields] at hf

theorem not_secondOrder (parameter : PublicParameter) (results : OtsKey → Option (Counter × Encoding))
    (domain : HashDomain) (payload : HashInput)
    (hchain : ∀ lay tree leaf chain step, domain ≠ .chain lay tree leaf chain step)
    (hfts : ∀ index κ leaf, domain ≠ .forsLeaf index κ leaf) :
    ¬SecondOrderInput parameter results (tweakableHashInput parameter domain payload) := by
  intro h
  rcases secondOrder_tweakable h with ⟨lay, tree, leaf, chain, step, heq, -⟩ | ⟨index, κ, leaf, heq⟩
  · exact hchain _ _ _ _ _ heq
  · exact hfts _ _ _ heq

theorem not_secondOrder_chain (parameter : PublicParameter) (results : OtsKey → Option (Counter × Encoding))
    (key : OtsKey) (chain : ChainIndex) (step : ChainStep) (payload : Digest)
    (h : PrunedGraph.KeyActive key.1 key.2.1 key.2.2 ∧ (preparedWord results key chain).val ≤ step.val) :
    ¬SecondOrderInput parameter results (chainInput parameter key chain step payload) := by
  intro hs
  rcases secondOrder_tweakable (domain := .chain key.1 key.2.1 key.2.2 chain step) hs with
    ⟨lay', tree', leaf', chain', step', heq, hnot⟩ | ⟨index, κ, leaf, heq⟩
  · simp only [HashDomain.chain.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    exact hnot h
  · cases heq

section Sample

variable (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs) (table : HiddenGraph.Table)

theorem cached_hitA (htable : tableExtending (knownOf fixed) table = table)
    (results : OtsKey → Option (Counter × Encoding)) (cacheF : QueryCache HashSpec)
    (f : QueryImpl HashSpec Id) (entries : List (HiddenCost.Entry HashInput))
    (hagree : ∀ input, Sum.inl input ∈ entries →
      f input = finalFn (sampleModel keyOutput highs remaining) table cacheF input)
    (hcached : CachedQueries (sampleModel keyOutput highs remaining) table cacheF entries)
    (input : HashInput) (hentry : Sum.inl input ∈ entries)
    (hmem : truncateHash (f input) ∈ targets (truncateHash keyOutput)
      (compTable keyOutput fixed highs remaining table results) input)
    (haccepted : ¬CacheMatch.Rejected input (f input))
    (hfirst : ¬SecondOrderInput (truncateHash keyOutput) results input) :
    CacheMatch.Bad (targetsA (truncateHash keyOutput) results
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
  refine ⟨input, _, hanswer, ?_, haccepted⟩
  unfold targetsA
  rw [ite_eq_right hfirst]
  exact hmem

theorem cached_read (cacheF : QueryCache HashSpec) (f : QueryImpl HashSpec Id)
    (entries : List (HiddenCost.Entry HashInput))
    (hagree : ∀ input, Sum.inl input ∈ entries →
      f input = finalFn (sampleModel keyOutput highs remaining) table cacheF input)
    (hcached : CachedQueries (sampleModel keyOutput highs remaining) table cacheF entries)
    (input : HashInput) (hentry : Sum.inl input ∈ entries)
    (hnot : ∀ query, (sampleModel keyOutput highs remaining).parse input = some query →
      ¬query.2 = table ((sampleModel keyOutput highs remaining).incoming query.1))
    (hpair : HiddenRows.pairAnswer (sampleModel keyOutput highs remaining) table input = none) :
    cacheF input = some (f input) := by
  obtain ⟨answer, hanswer⟩ := Option.ne_none_iff_exists'.mp (hcached input hentry hnot hpair)
  have hfin := finalFn_unparsed keyOutput highs table cacheF input hnot hpair
  rw [hanswer] at hfin
  rw [hanswer, (hagree input hentry).trans hfin]
  rfl

theorem chain_not_pair (key : OtsKey) (chain : ChainIndex) (step : ChainStep) (payload : Digest) :
    HiddenRows.pairAnswer (sampleModel keyOutput highs remaining) table
      (chainInput (truncateHash keyOutput) key chain step payload) = none := by
  unfold chainInput
  exact tweakable_not_pair keyOutput highs table _ _ (by trivial)
    (fun index κ nd h => by simp [pairPosition, Position.domain] at h)

theorem fleaf_not_pair (index : Index) (κ : FTree) (leaf : FLeaf) (payload : Digest) :
    HiddenRows.pairAnswer (sampleModel keyOutput highs remaining) table
      (fleafInput (truncateHash keyOutput) index κ leaf payload) = none := by
  unfold fleafInput
  exact tweakable_not_pair keyOutput highs table _ _ (by trivial)
    (fun index κ nd h => by simp [pairPosition, Position.domain] at h)

theorem chain_not_row (key : OtsKey)
    (hactive : PrunedGraph.KeyActive key.1 key.2.1 key.2.2)
    (chain : ChainIndex) (step : ChainStep) (payload : Digest)
    (hne : payload ≠ table (.chain key.1 key.2.1 key.2.2 chain ⟨step.val, by have := step.isLt; omega⟩)) :
    ∀ query, (sampleModel keyOutput highs remaining).parse
      (chainInput (truncateHash keyOutput) key chain step payload) = some query →
      ¬query.2 = table ((sampleModel keyOutput highs remaining).incoming query.1) := by
  intro query hparse hmatch
  have hp : (sampleModel keyOutput highs remaining).parse
      (chainInput (truncateHash keyOutput) key chain step payload) =
      some (.chain key.1 key.2.1 key.2.2 chain step, payload) := by
    rw [sampleModel_parse]
    exact parse_input _ _ (.chain key.1 key.2.1 key.2.2 chain step, payload) hactive
  rw [hp, Option.some.injEq] at hparse
  subst hparse
  rw [sampleModel_incoming] at hmatch
  exact hne hmatch

theorem fleaf_not_row (index : Index) (κ : FTree) (leaf : FLeaf) (payload : Digest)
    (hne : payload ≠ table (.fors index κ leaf 0)) :
    ∀ query, (sampleModel keyOutput highs remaining).parse
      (fleafInput (truncateHash keyOutput) index κ leaf payload) = some query →
      ¬query.2 = table ((sampleModel keyOutput highs remaining).incoming query.1) := by
  intro query hparse hmatch
  have hp : (sampleModel keyOutput highs remaining).parse
      (fleafInput (truncateHash keyOutput) index κ leaf payload) =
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

variable (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs) {remaining : RemainingOutputs}
  (results : OtsKey → Option (Counter × Encoding)) (known : HiddenReveal.Knowledge Coordinate)
  (hknown : ∀ c v, known c = some v →
    knownOf fixed c = some v ∨ AboveWord results c)

include hknown in
theorem reach_expose (reveals : List Coordinate) {coordinate : Coordinate}
    (h : Reach (sampleModel keyOutput highs remaining) known reveals coordinate) :
    Reach (sampleModel keyOutput highs remaining) (knownOf fixed)
      (reveals ++ aboveList results) coordinate :=
  reach_mono _ (fun c v hc => by
      rcases hknown c v hc with h | h
      · exact .known c v h
      · exact .reveal c (List.mem_append_right _ (mem_aboveList.mpr h)))
    (fun c hc => .reveal c (List.mem_append_left _ hc)) h

include hknown in
theorem queried_fleaf_revealedA (table : HiddenGraph.Table) (reveals : List Coordinate)
    (entries : List (HiddenCost.Entry HashInput))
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
  have hmem' := reach_fors keyOutput highs _ (fun c v hc => Or.inl (knownOf_known fixed c v hc)) _ _
    (reach_expose keyOutput fixed highs results known hknown reveals hreach) index κ leaf rfl
  rcases List.mem_append.mp hmem' with h | h
  · exact h
  · exact False.elim (mem_aboveList.mp h)

include hknown in
theorem queried_chain_reachA (table : HiddenGraph.Table) (reveals : List Coordinate)
    (entries : List (HiddenCost.Entry HashInput))
    (hguess : NoHiddenGuess (sampleModel keyOutput highs remaining) table known reveals entries)
    (key : OtsKey) (hactive : PrunedGraph.KeyActive key.1 key.2.1 key.2.2)
    (hreveals : ∀ (chain : ChainIndex) (position : Digit),
      Coordinate.chain key.1 key.2.1 key.2.2 chain position ∈ reveals →
        (preparedWord results key chain).val ≤ position.val)
    (chain : ChainIndex) (step : ChainStep)
    (hmem : Sum.inl (tweakableHashInput (truncateHash keyOutput) (.chain key.1 key.2.1 key.2.2 chain step)
      (bytesLE hashBytes (table (.chain key.1 key.2.1 key.2.2 chain ⟨step.val, by have := step.isLt; omega⟩)))) ∈
        entries) :
    (preparedWord results key chain).val ≤ step.val := by
  have hparse : (sampleModel keyOutput highs remaining).parse
      (tweakableHashInput (truncateHash keyOutput) (.chain key.1 key.2.1 key.2.2 chain step)
        (bytesLE hashBytes (table (.chain key.1 key.2.1 key.2.2 chain ⟨step.val, by have := step.isLt; omega⟩)))) =
      some (.chain key.1 key.2.1 key.2.2 chain step,
        table (.chain key.1 key.2.1 key.2.2 chain ⟨step.val, by have := step.isLt; omega⟩)) := by
    rw [sampleModel_parse]
    exact parse_input _ _ (.chain key.1 key.2.1 key.2.2 chain step, _) hactive
  have hreach := hguess _ hmem _ hparse (by rw [sampleModel_incoming]; rfl)
  rw [sampleModel_incoming] at hreach
  refine reach_chain keyOutput highs _ (fun c v hc => Or.inl (knownOf_known fixed c v hc)) _ key.1 key.2.1 key.2.2 hactive
    (preparedWord results key) ?_ _
    (reach_expose keyOutput fixed highs results known hknown reveals hreach) chain _ rfl
  intro chain' position hposition
  rcases List.mem_append.mp hposition with h | h
  · exact hreveals chain' position h
  · exact (mem_aboveList.mp h).2

include hknown in
theorem chain_below_ne (table : HiddenGraph.Table) (reveals : List Coordinate)
    (entries : List (HiddenCost.Entry HashInput))
    (hguess : NoHiddenGuess (sampleModel keyOutput highs remaining) table known reveals entries)
    (key : OtsKey) (hactive : PrunedGraph.KeyActive key.1 key.2.1 key.2.2)
    (hreveals : ∀ (chain : ChainIndex) (position : Digit),
      Coordinate.chain key.1 key.2.1 key.2.2 chain position ∈ reveals →
        (preparedWord results key chain).val ≤ position.val)
    (chain : ChainIndex) (step : ChainStep) (payload : Digest)
    (hlt : step.val < (preparedWord results key chain).val)
    (hmem : Sum.inl (chainInput (truncateHash keyOutput) key chain step payload) ∈ entries) :
    payload ≠ table (.chain key.1 key.2.1 key.2.2 chain ⟨step.val, by have := step.isLt; omega⟩) := by
  intro heq
  rw [heq] at hmem
  have hle := queried_chain_reachA keyOutput fixed highs results known hknown table reveals entries
    hguess key hactive hreveals chain step hmem
  omega

end Reach

/-! ### Hits, contacts and the refined case analysis -/

section Hits

variable [ShakeTable]
variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (seed : MasterSeed)
  (labels : CanonicalGraphLabels) (hconsistent : Consistent f parameter seed labels)

include hconsistent in
theorem treeHit_hitA (hboundary : BoundaryCorrect parameter seed labels) (pk : PublicKey)
    (hparameter : pk.parameter = parameter) (message : Message) (signature : Signature) (j : Nat)
    (h : SignatureWitness.TreeHit f pk seed message signature j) :
    ∃ input ∈ SignatureWitness.trace f pk message signature,
      truncateHash (f input) ∈ targets parameter (graphTable f parameter seed labels) input ∧
      ∀ results, ¬SecondOrderInput parameter results input := by
  subst hparameter
  obtain ⟨-, value, -, hrun, hcase⟩ := h
  generalize hlay : layerUp j = lay at hrun hcase
  generalize htree : SignatureWitness.keyTree (SignatureWitness.index f pk message signature) lay = tree
    at hrun hcase
  generalize hleaf : SignatureWitness.keyLeaf (SignatureWitness.index f pk message signature) lay = leaf
    at hrun hcase
  generalize hpath : signaturePath signature lay = path at hrun hcase
  have hmem : ∀ level, level < layerHeight lay →
      merkleInput f pk.parameter (fun height index => .node lay tree height index) leaf.val path
        value level ∈ SignatureWitness.trace f pk message signature := by
    intro level hlevel
    apply hrun
    rw [← merkleFold_treeFold]
    exact merkleInput_mem f pk.parameter _ leaf.val path value (layerHeight lay) level hlevel
  have hnode : ∀ level results, ¬SecondOrderInput pk.parameter results
      (merkleInput f pk.parameter (fun height index => .node lay tree height index) leaf.val path
        value level) := fun level results => by
    unfold merkleInput
    exact not_secondOrder _ _ _ _ (fun _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
  rcases hcase with ⟨reference, hreference, level, hlevel, hparent, hne, hout⟩ |
    ⟨hlaytop, level, hlevel, ⟨hlower, hpositive, hsurrogate⟩, haddress⟩
  · refine ⟨_, hmem level hlevel, ?_, hnode level⟩
    have hpos := active_hit f pk.parameter seed labels
      (treePosition lay tree (level + 1) (hlevel.trans_le (layerHeight_le lay))
        ⟨reference.val / 2 ^ (level + 1), (Nat.div_le_self _ _).trans_lt reference.isLt⟩)
      (tree_path_active lay tree reference hreference (level + 1) hlevel)
      (orderedPayload (leaf.val.testBit level)
        (merkleValue f pk.parameter (fun height index => .node lay tree height index) leaf.val
          path value level) (path level))
      (by unfold orderedPayload; split <;> (simp only [nodePayload, List.length_append, bytesLE_length]; omega))
      (by
        rw [tree_path_input f pk.parameter seed labels hconsistent hboundary lay tree reference
          hreference level hlevel]
        intro heq
        apply hne
        unfold merkleInput
        rw [hparent]
        exact heq)
      (by
        rw [tree_path_value f pk.parameter seed labels hconsistent hboundary lay tree reference
          hreference (level + 1) hlevel]
        change truncateHash (f (tweakableHashInput pk.parameter
          (.node lay tree (level + 1) (reference.val / 2 ^ (level + 1))) _)) = _
        rw [← hparent]
        exact hout)
    unfold merkleInput
    rw [hparent]
    exact hpos
  · subst hlaytop
    have htop : tree = rootTree := by
      rw [← htree]; exact Completeness.treeIndexAt_top _
    subst htop
    refine ⟨_, hmem (level - 1) (by omega), ?_, hnode (level - 1)⟩
    have hlevel' : level < maxLayerHeight := hlevel.trans_le (layerHeight_le _)
    have hentry := PrunedGraph.referenceTable_surrogate pk.parameter (otsSecrets f pk.parameter seed)
      (ftsSecrets f pk.parameter seed) (surrogates pk.parameter seed) labels topLayer rootTree
      ⟨level, hlevel'⟩ hpositive rfl rfl hlower
    have hinput : merkleInput f pk.parameter (fun height index => .node topLayer rootTree height index)
        leaf.val path value (level - 1) =
        tweakableHashInput pk.parameter (.node topLayer rootTree level (boundaryIndex level))
          (orderedPayload (leaf.val.testBit (level - 1))
            (merkleValue f pk.parameter (fun height index => .node topLayer rootTree height index)
              leaf.val path value (level - 1)) (path (level - 1))) := by
      simp only [merkleInput, Nat.sub_add_cancel hpositive, haddress]
    rw [hinput]
    unfold graphTable
    rw [targets_at_entry _ _ _ _ (by unfold orderedPayload; split <;> (simp only [nodePayload, List.length_append, bytesLE_length]; omega))
      _ hentry]
    simp only [reduceCtorEq, ↓reduceIte, Finset.mem_singleton]
    rw [← hinput]
    exact hsurrogate

include hconsistent in
theorem nodeException_hitA (index : Index) (leaves : FTree → FLeaf) (opening : FTree → TreeOpening)
    (h : Fors.NodeException f parameter index seed leaves opening) :
    ∃ input ∈ queriedInputs f (forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey),
      truncateHash (f input) ∈ targets parameter (graphTable f parameter seed labels) input ∧
      ∀ results, ¬SecondOrderInput parameter results input := by
  rcases h with ⟨κ, level, hlevel, -, hneq, hout⟩ | hroots
  · have hcanon : Fors.leafValue f parameter index κ (leaves κ)
        (Completeness.forsSecretValue f parameter index κ seed (leaves κ)) =
          Completeness.forsLeafValue f parameter index κ seed (leaves κ) := by
      rw [Fors.leafValue_canonical, Completeness.forsNodeValue_zero]
    have hl1 : level + 1 ≤ forsHeight := hlevel
    rw [hcanon] at hneq hout
    refine ⟨_, Fors.nodeInput_mem f parameter index leaves opening κ level hlevel,
      active_hit' f parameter seed labels (forsPosition index κ (level + 1) hl1
        ⟨(leaves κ).val / 2 ^ (level + 1), (Nat.div_le_self _ _).trans_lt (leaves κ).isLt⟩)
        trivial _ ⟨_, by rw [fors_path_domain index κ (leaves κ) level hlevel]; rfl⟩
        (by unfold merkleInput orderedPayload; split <;> (simp only [tweakableHashInput_length', nodePayload, List.length_append, bytesLE_length]; omega))
        ?_ ?_, fun results => ?_⟩
    · rw [fors_path_input f parameter seed labels hconsistent index κ _ level hlevel]
      exact hneq
    · rw [fors_path_value f parameter seed labels hconsistent index κ _ (level + 1) hl1]
      exact hout
    · unfold merkleInput
      rw [Fors.forsDomain, dite_eq_left ⟨Nat.succ_pos level, hl1⟩]
      exact not_secondOrder _ _ _ _ (fun _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
  · refine ⟨_, Fors.rootsInput_mem f parameter index leaves opening,
      active_hit' f parameter seed labels (.froots index) trivial _ ⟨_, rfl⟩
        (by rw [Fors.rootsInput, tweakableHashInput_length', rootsPayload, Short.flatMap_bytes_length]; have := hashBytes_mul_ne forsTrees; omega) ?_ ?_,
        fun results => ?_⟩
    · rw [froots_input_canonical f parameter seed labels hconsistent index]
      exact hroots.input_ne
    · rw [froots_value f parameter seed labels hconsistent index]
      exact hroots.2
    · exact not_secondOrder _ _ (.forsRoots index) _ (fun _ _ _ _ _ h => by cases h)
        (fun _ _ _ h => by cases h)

end Hits

theorem leafMatch_contact [ShakeTable] (keyOutput : HashOutput) (highs : CoordinateHighs) {remaining : RemainingOutputs} (table : HiddenGraph.Table)
    (cacheF : QueryCache HashSpec) (f : QueryImpl HashSpec Id) (entries : List (HiddenCost.Entry HashInput))
    (hagree : ∀ input, Sum.inl input ∈ entries →
      f input = finalFn (sampleModel keyOutput highs remaining) table cacheF input)
    (hcached : CachedQueries (sampleModel keyOutput highs remaining) table cacheF entries)
    (seed : MasterSeed) (hcoord : GraphView.CoordinatesCorrect f (truncateHash keyOutput) seed table)
    (index : Index) (κ : FTree) (leaf : FLeaf) (secret : Digest)
    (hmatch : Fors.LeafMatch f (truncateHash keyOutput) index κ seed leaf secret)
    (hmem : Sum.inl (fleafInput (truncateHash keyOutput) index κ leaf secret) ∈ entries) :
    FContactAt (truncateHash keyOutput) table cacheF index κ leaf := by
  obtain ⟨hne, heq⟩ := hmatch
  have hcanon : Fors.leafValue f (truncateHash keyOutput) index κ leaf
      (Completeness.forsSecretValue f (truncateHash keyOutput) index κ seed leaf) =
        Completeness.forsLeafValue f (truncateHash keyOutput) index κ seed leaf := by
    rw [Fors.leafValue_canonical, Completeness.forsNodeValue_zero]
  have hne' : secret ≠ table (.fors index κ leaf 0) := by
    rw [(hcoord.2 index κ leaf).1]
    exact hne
  refine ⟨secret, f (fleafInput (truncateHash keyOutput) index κ leaf secret), hne',
    cached_read keyOutput highs remaining table cacheF f entries hagree hcached _ hmem
      (fleaf_not_row keyOutput highs remaining table index κ leaf secret hne')
      (fleaf_not_pair keyOutput highs remaining table index κ leaf secret), ?_⟩
  rw [(hcoord.2 index κ leaf).2, ← hcanon, ← heq]
  simp only [fleafInput, Fors.leafValue, forsLeafHash, Completeness.eval_tweakableHash]

/-! ### A used contact has an opened sibling -/

section Sibling

/-- The verifier's node query of height 1 on a leaf match with the canonical path is the canonical pair input
of the node above the leaf: the canonical values of the two leaves below it. -/
theorem leafMatch_pairInput [ShakeTable] (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (index : Index) (κ : FTree) (seed : MasterSeed) (leaf : FLeaf) (secret : Digest)
    (path : Fin forsHeight → Digest)
    (hpath : path = Fors.canonicalPath f parameter index κ seed leaf)
    (hmatch : Fors.LeafMatch f parameter index κ seed leaf secret) :
    merkleInput f parameter (Fors.forsDomain index κ) leaf.val (Fors.extendPath path)
        (Fors.leafValue f parameter index κ leaf secret) 0 =
      pairInput parameter index κ (pairOf leaf)
        (Completeness.forsLeafValue f parameter index κ seed (pairLeft (pairOf leaf)))
        (Completeness.forsLeafValue f parameter index κ seed (pairRight (pairOf leaf))) := by
  have hdom : Fors.forsDomain index κ (0 + 1) (leaf.val / 2 ^ (0 + 1)) =
      (pairPosition index κ (pairOf leaf)).domain := by
    rw [Fors.forsDomain, dite_eq_left ⟨Nat.succ_pos 0, forsHeight_pos⟩]
    show HashDomain.forsNode _ _ _ _ = HashDomain.forsNode _ _ _ _
    congr 1
    apply Fin.ext
    show leaf.val / 2 ^ (0 + 1) % 2 ^ forsHeight = leaf.val / 2
    rw [Nat.zero_add, Nat.pow_one]
    exact Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt leaf.isLt)
  have hcur : Fors.leafValue f parameter index κ leaf secret =
      Completeness.forsLeafValue f parameter index κ seed leaf := by
    rw [hmatch.2, Fors.leafValue_canonical, Completeness.forsNodeValue_zero]
  have hsibling : Fors.extendPath path 0 = Completeness.forsLeafValue f parameter index κ seed (sib leaf) := by
    rw [Fors.extendPath, dite_eq_left forsHeight_pos, hpath, ← Completeness.forsNodeValue_zero]
    show Completeness.forsNodeValue f parameter index κ seed 0 (Nat.xor (leaf.val / 2 ^ 0) 1) = _
    rw [Nat.pow_zero, Nat.div_one]
    rfl
  unfold merkleInput pairInput
  rw [merkleValue_zero, hdom, hcur, hsibling, Nat.testBit_zero]
  rcases pair_cases leaf with ⟨hl, hs⟩ | ⟨hl, hs⟩
  · have hv : leaf.val = 2 * (leaf.val / 2) := congrArg Fin.val hl
    rw [← hl, ← hs, decide_eq_false (by omega)]
    rfl
  · have hv : leaf.val = 2 * (leaf.val / 2) + 1 := congrArg Fin.val hl
    rw [← hl, ← hs, decide_eq_true (by omega)]
    rfl

variable {model : HiddenRows.Model HashInput HashOutput Address Coordinate}

/-- From knowledge holding no FORS coordinate, a reachable FORS coordinate was revealed or is the value of a
revealed secret. -/
theorem reach_forsValue (hMi : model.incoming = Address.inputCoordinate)
    (hMo : model.outgoing = Address.outputCoordinate)
    (known : HiddenReveal.Knowledge Coordinate)
    (hknown : ∀ index κ leaf q, known (.fors index κ leaf q) = none)
    (reveals : List Coordinate) (coordinate : Coordinate)
    (h : Reach model known reveals coordinate) :
    ∀ index κ leaf q, coordinate = .fors index κ leaf q →
      Coordinate.fors index κ leaf q ∈ reveals ∨ Coordinate.fors index κ leaf 0 ∈ reveals := by
  induction h with
  | known coordinate value hvalue =>
      intro index κ leaf q heq
      rw [heq, hknown] at hvalue
      cases hvalue
  | reveal coordinate hmem =>
      intro index κ leaf q heq
      subst heq
      exact Or.inl hmem
  | succ address _ ih =>
      intro index κ leaf q heq
      rw [hMo] at heq
      rw [hMi] at ih
      cases address with
      | chain lay tree leaf' chain step => cases heq
      | fleaf index' κ' leaf' =>
          simp only [Address.outputCoordinate, Coordinate.fors.injEq] at heq
          obtain ⟨rfl, rfl, rfl, -⟩ := heq
          exact Or.inr ((ih index' κ' leaf' 0 rfl).elim id id)

/-- A revealed leaf value comes from a logged signature that opened the leaf or its sibling, and that
signature revealed the secret of the leaf it opened. -/
theorem revealed_value_opened [ShakeTable] (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : GraphView.PublicData) (log : QueryLog SigningSpec) (reveals : List Coordinate)
    (hgood : LogGood f parameter seed data log reveals)
    (hsigned : SignedRevealed f parameter data log reveals)
    (index : Index) (κ : FTree) (leaf : FLeaf)
    (hmem : Coordinate.fors index κ leaf 1 ∈ reveals) :
    Coordinate.fors index κ leaf 0 ∈ reveals ∨ Coordinate.fors index κ (sib leaf) 0 ∈ reveals := by
  obtain ⟨entry, hentry, signature, hsig, hcoordinate⟩ := hgood.2 _ hmem
  have hsecret := fun κ' => SignedRevealed.fors_mem f hsigned entry hentry signature hsig κ' 0
  unfold revealsOf at hcoordinate
  dsimp only at hcoordinate
  generalize evalWithAnswerFn f (messageDigest parameter data.root entry.1
    signature.randomness : OracleComp HashSpec MessageDigest) = digest at hcoordinate hsecret
  cases hfound : GraphView.assembledEncodings f parameter data (digestIndex digest) with
  | none => rw [hfound] at hcoordinate; cases hcoordinate
  | some found =>
      rw [hfound] at hcoordinate
      rcases List.mem_append.mp hcoordinate with hchain | hfts
      · unfold wotsReveals at hchain
        obtain ⟨l, hl, hchain⟩ := List.mem_flatten.mp hchain
        obtain ⟨lay', rfl⟩ := List.mem_ofFn.mp hl
        obtain ⟨chain', hchain'⟩ := List.mem_ofFn.mp hchain
        cases hchain'
      · obtain ⟨l, hl, hfts'⟩ := List.mem_flatten.mp hfts
        obtain ⟨κ', rfl⟩ := List.mem_ofFn.mp hl
        rcases mem_treeReveals hfts' with h | h | h
        · simp only [Coordinate.fors.injEq] at h
          exact absurd h.2.2.2 (by decide)
        · simp only [Coordinate.fors.injEq] at h
          obtain ⟨rfl, rfl, rfl, -⟩ := h
          exact Or.inl (hsecret κ)
        · simp only [Coordinate.fors.injEq] at h
          obtain ⟨rfl, rfl, rfl, -⟩ := h
          right
          rw [sib_sib]
          exact hsecret κ

/-- A used contact has an opened sibling. An accepted opening of a tree with the canonical path and a leaf
match made the verifier query the canonical pair input of the node of height 1 above the leaf, so in a
non-stopped run the value of the matched leaf was reachable; from knowledge holding no FORS coordinate, it was
revealed by a logged signature, which opened the leaf or its sibling, or the leaf's own secret was revealed. -/
theorem leafMatch_sibling_revealed [ShakeTable] {parameter : PublicParameter} {active : Address → Prop}
    {label : Index → FTree → PairIndex → HashOutput}
    (hMp : model.parse = HiddenGraph.parse parameter active)
    (hMi : model.incoming = Address.inputCoordinate) (hMo : model.outgoing = Address.outputCoordinate)
    (hpair : model.pair = pairRow parameter label)
    (known : HiddenReveal.Knowledge Coordinate)
    (hknown : ∀ index κ leaf q, known (.fors index κ leaf q) = none)
    (table : HiddenGraph.Table) (reveals : List Coordinate) (entries : List (HiddenCost.Entry HashInput))
    (hguessP : NoHiddenPair model table known reveals entries)
    (f : QueryImpl HashSpec Id) (seed : MasterSeed)
    (hcoord : GraphView.CoordinatesCorrect f parameter seed table)
    (data : GraphView.PublicData) (log : QueryLog SigningSpec)
    (hgood : LogGood f parameter seed data log reveals)
    (hsigned : SignedRevealed f parameter data log reveals)
    (index : Index) (κ : FTree) (leaf : FLeaf) (secret : Digest) (path : Fin forsHeight → Digest)
    (htrace : Sum.inl (merkleInput f parameter (Fors.forsDomain index κ) leaf.val
      (Fors.extendPath path) (Fors.leafValue f parameter index κ leaf secret) 0) ∈ entries)
    (hpath : path = Fors.canonicalPath f parameter index κ seed leaf)
    (hmatch : Fors.LeafMatch f parameter index κ seed leaf secret) :
    Coordinate.fors index κ leaf 0 ∈ reveals ∨ Coordinate.fors index κ (sib leaf) 0 ∈ reveals := by
  rw [leafMatch_pairInput f _ index κ seed leaf secret path hpath hmatch] at htrace
  have hboth := hguessP _ htrace (by rw [hMp]; exact parse_pairInput _ _ _ _ _ _ _) _
    (by rw [hpair]; exact pairRow_input _ _ _ _ _ _ _)
    ⟨(hcoord.2 index κ _).2, (hcoord.2 index κ _).2⟩
  have hreach : Reach model known reveals (.fors index κ leaf 1) := by
    rcases pair_cases leaf with ⟨hl, -⟩ | ⟨hl, -⟩
    · rw [hl]
      exact hboth.1
    · rw [hl]
      exact hboth.2
  rcases reach_forsValue hMi hMo known hknown reveals _ hreach index κ leaf 1 rfl with h | h
  · exact revealed_value_opened f _ seed data log reveals hgood hsigned index κ leaf h
  · exact Or.inl h

end Sibling

attribute [local irreducible] ReferenceChoice.selection encodingAttemptLimit

set_option maxHeartbeats 1000000 in
/-- Refined case analysis: for an answer function consistent with the sample and agreeing with the
final cache on the run's queries, an accepted fresh forgery yields a cached first-order hit, a WOTS
event at a retained key, a FORS contact at a revealed leaf, two FORS contacts at one instance, a
near cover, or a cover of a cached, landed, unsigned digest. -/
theorem badA_of_accepted [ShakeTable] (hb : 0 < keptHeight topLayer) (keyOutput : HashOutput) (fixed : HiddenGraph.Table)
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
    (hword : ∀ key : OtsKey, PrunedGraph.KeyActive key.1 key.2.1 key.2.2 →
      ReferenceChoice.word f (truncateHash keyOutput) key.1 key.2.1 key.2.2
        (SignatureWitness.keyMessageValue f (truncateHash keyOutput) seed key) = preparedWord results key)
    (hagree : ∀ input, Sum.inl input ∈ entries →
      f input = finalFn (sampleModel keyOutput highs remaining) table cacheF input)
    (hcached : CachedQueries (sampleModel keyOutput highs remaining) table cacheF entries)
    (known : HiddenReveal.Knowledge Coordinate)
    (hknown : ∀ c v, known c = some v → knownOf fixed c = some v ∨
      AboveWord results c)
    (hguess : NoHiddenGuess (sampleModel keyOutput highs remaining) table known reveals entries)
    (hguessP : NoHiddenPair (sampleModel keyOutput highs remaining) table known reveals entries)
    (forgery : SignedMessage) (log : QueryLog SigningSpec)
    (htrace : ∀ input ∈ SignatureWitness.trace f ⟨(sampleData keyOutput fixed highs remaining).root,
      truncateHash keyOutput⟩ forgery.message forgery.signature, Sum.inl input ∈ entries)
    (hgood : LogGood f (truncateHash keyOutput) seed (sampleData keyOutput fixed highs remaining)
      log reveals)
    (hsigned : SignedRevealed f (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining)
      log reveals)
    (hverify : evalWithAnswerFn f (Concrete.verify ⟨(sampleData keyOutput fixed highs remaining).root,
      truncateHash keyOutput⟩ forgery.message forgery.signature : OracleComp HashSpec Bool) = true)
    (hvalid : SigningTranscript.Valid log) (hnotContains : ¬SigningTranscript.Contains log forgery) :
    badA keyOutput fixed highs remaining results table
      (((some (forgery, log, true), reveals), entries), cacheF) := by
  have hfirstFull : ∀ input ∈ SignatureWitness.trace f ⟨(sampleData keyOutput fixed highs remaining).root,
      truncateHash keyOutput⟩ forgery.message forgery.signature,
      truncateHash (f input) ∈ targets (truncateHash keyOutput)
        (fullTable f (truncateHash keyOutput) seed
          (labelsOf (materialT keyOutput fixed highs remaining table)
            (answersT fixed highs remaining table))) input →
      ¬CacheMatch.Rejected input (f input) →
      ¬SecondOrderInput (truncateHash keyOutput) results input →
      badA keyOutput fixed highs remaining results table
        (((some (forgery, log, true), reveals), entries), cacheF) := by
    intro input hinput hmem haccepted hnot
    left
    rw [hfull] at hmem
    exact cached_hitA keyOutput fixed highs remaining table htable results cacheF f entries hagree hcached
      input (htrace input hinput) hmem haccepted hnot
  have hfirst : ∀ input ∈ SignatureWitness.trace f ⟨(sampleData keyOutput fixed highs remaining).root,
      truncateHash keyOutput⟩ forgery.message forgery.signature,
      truncateHash (f input) ∈ targets (truncateHash keyOutput)
        (graphTable f (truncateHash keyOutput) seed
          (labelsOf (materialT keyOutput fixed highs remaining table)
            (answersT fixed highs remaining table))) input →
      ¬SecondOrderInput (truncateHash keyOutput) results input →
      badA keyOutput fixed highs remaining results table
        (((some (forgery, log, true), reveals), entries), cacheF) :=
    fun input hinput hmem => hfirstFull input hinput (graph_targets_subset _ _ _ _ _ hmem)
      (graph_hit_accepted _ _ _ _ _ _ hmem)
  -- revealed chain values are at or above the word, so chain queries below it are not guesses
  have hreveals : ∀ key : OtsKey, PrunedGraph.KeyActive key.1 key.2.1 key.2.2 →
      ∀ (chain : ChainIndex) (position : Digit),
      Coordinate.chain key.1 key.2.1 key.2.2 chain position ∈ reveals →
        (preparedWord results key chain).val ≤ position.val := by
    intro key hactive chain position h
    rw [← hword key hactive]
    exact revealed_chain_word f _ seed _ log reveals hgood hdata key.1 key.2.1 key.2.2 hactive chain position h
  have hbelow : ∀ key : OtsKey, PrunedGraph.KeyActive key.1 key.2.1 key.2.2 →
      ∀ (chain : ChainIndex) (step : ChainStep) (payload : Digest),
      step.val < (preparedWord results key chain).val →
      Sum.inl (chainInput (truncateHash keyOutput) key chain step payload) ∈ entries →
      payload ≠ table (.chain key.1 key.2.1 key.2.2 chain ⟨step.val, by have := step.isLt; omega⟩) ∧
      cacheF (chainInput (truncateHash keyOutput) key chain step payload) =
        some (f (chainInput (truncateHash keyOutput) key chain step payload)) := by
    intro key hactive chain step payload hlt hmem
    have hne := chain_below_ne keyOutput fixed highs results known hknown table reveals entries hguess
      key hactive (hreveals key hactive) chain step payload hlt hmem
    exact ⟨hne, cached_read keyOutput highs remaining table cacheF f entries hagree hcached _ hmem
      (chain_not_row keyOutput highs remaining table key hactive chain step payload hne)
      (chain_not_pair keyOutput highs remaining table key chain step payload)⟩
  -- the knowledge holds no FORS coordinate: no leaf value is fixed, and the exposed ones are chain values
  have hnone : ∀ index κ leaf q, known (.fors index κ leaf q) = none := by
    intro index κ leaf q
    cases hc : known (.fors index κ leaf q) with
    | none => rfl
    | some v =>
        rcases hknown _ v hc with h | h
        · exact (knownOf_known fixed _ v h).elim
        · exact h.elim
  set pk : PublicKey := ⟨(sampleData keyOutput fixed highs remaining).root,
    truncateHash keyOutput⟩ with hpk
  rcases SignatureWitness.accepted_recovered_classification f pk seed forgery.message forgery.signature hb
      hdata.root hverify with
    ⟨counter, hchosen, hrec⟩ | ⟨j, -, htree⟩ | ⟨hland, lay, hwots⟩
  ·
    set digest := verificationDigest f pk forgery.message forgery.signature with hdigestDef
    set index := SignatureWitness.index f pk forgery.message forgery.signature with hindex
    set leaves := digestLeaves digest with hleavesDef
    have hindex' : index = digestIndex digest := rfl
    have hleafMem : ∀ κ, Sum.inl (fleafInput (truncateHash keyOutput) index κ (leaves κ)
        (forgery.signature.fors κ).secret) ∈ entries := fun κ =>
      htrace _ (SignatureWitness.verification_fors_run f pk forgery.message forgery.signature _
        (Fors.leafInput_mem f _ index leaves forgery.signature.fors κ))
    have hcov : ∀ κ, Coordinate.fors index κ (leaves κ) 0 ∈ reveals →
        TreeCov (revealedSet reveals) (fullDigestView digest) κ := by
      intro κ h
      simp only [TreeCov, fullDigestView, revealedSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hindex', ← hleavesDef]
      exact h
    rcases hrec.fors_classification with hN | hall
    · obtain ⟨input, hinput, hmem, hnot⟩ := nodeException_hitA f (truncateHash keyOutput) seed _ hcons
        index leaves forgery.signature.fors hN
      exact hfirst input (SignatureWitness.verification_fors_run f pk _ _ _ hinput) hmem (hnot results)
    have hcontact : ∀ κ, Fors.LeafMatch f (truncateHash keyOutput) index κ seed (leaves κ)
        (forgery.signature.fors κ).secret →
        FContactAt (truncateHash keyOutput) table cacheF index κ (leaves κ) :=
      fun κ hm => leafMatch_contact keyOutput highs table cacheF f entries hagree hcached seed hcoord
        index κ (leaves κ) _ hm (hleafMem κ)
    -- a canonical secret was queried, so it was revealed
    have hcanonRev : ∀ κ, (forgery.signature.fors κ).secret =
        Completeness.forsSecretValue f (truncateHash keyOutput) index κ seed (leaves κ) →
        Coordinate.fors index κ (leaves κ) 0 ∈ reveals := by
      intro κ hval
      have hm := hleafMem κ
      rw [hval, ← (hcoord.2 index κ (leaves κ)).1] at hm
      exact queried_fleaf_revealedA keyOutput fixed highs results known hknown table reveals entries
        hguess index κ (leaves κ) hm
    by_cases hrc : ∃ κ, Fors.LeafMatch f (truncateHash keyOutput) index κ seed (leaves κ)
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
      have hopen : Fors.Opening f (truncateHash keyOutput) index seed leaves forgery.signature.fors := by
        intro κ
        refine ⟨?_, (hall κ).1⟩
        rcases (hall κ).2 with hcan | hm
        · exact hcan
        · exact absurd (hrevAll κ) (hrc κ hm)
      obtain ⟨randomness, hlandR, hfinish⟩ := hgood.1 entry hentry honest hhonest
      rw [hmessage] at hlandR hfinish
      have heq := canonical_signed_eq f (Completeness.honestKey f seed (truncateHash keyOutput)
        (sampleData keyOutput fixed highs remaining).root 0) (Completeness.keptCorrect_honestKey f _ _ _ _)
        forgery.message randomness
        forgery.signature honest hlandR hfinish hrandomness counter hchosen (hrec.canonical hopen)
      apply hnotContains
      exact ⟨entry, hentry, hmessage, by rw [hhonest, heq]⟩
    have hunsigned : ∀ entry ∈ log, ∀ signature, entry.2 = some signature →
        ¬(entry.1 = forgery.message ∧ signature.randomness = forgery.signature.randomness) :=
      fun entry hentry honest hhonest hpair => hsignedPair ⟨entry, hentry, honest, hhonest, hpair.1, hpair.2⟩
    have hdig := cachedDigest_eq keyOutput highs table cacheF f entries hagree hcached _
      forgery.message forgery.signature htrace
    by_cases htwo : ∃ κ κ', κ ≠ κ' ∧
        Fors.LeafMatch f (truncateHash keyOutput) index κ seed (leaves κ)
          (forgery.signature.fors κ).secret ∧
        Fors.LeafMatch f (truncateHash keyOutput) index κ' seed (leaves κ')
          (forgery.signature.fors κ').secret
    · obtain ⟨κ, κ', hne, hm, hm'⟩ := htwo
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨index, κ, leaves κ, κ', leaves κ',
        fun h => hne (congrArg Prod.fst h), hcontact κ hm, hcontact κ' hm'⟩)))
    by_cases hone : ∃ κ, Fors.LeafMatch f (truncateHash keyOutput) index κ seed (leaves κ)
        (forgery.signature.fors κ).secret
    · obtain ⟨κ, hm⟩ := hone
      -- the verifier's node query of height 1 at tree `κ` reads the value of the matched leaf: a signature
      -- opened the leaf or its sibling, and the leaf's secret was not revealed
      have hsibRev : Coordinate.fors index κ (sib (leaves κ)) 0 ∈ reveals :=
        (leafMatch_sibling_revealed (sampleModel_parse keyOutput highs) (sampleModel_incoming keyOutput highs)
          (sampleModel_outgoing keyOutput highs) (sampleModel_pair keyOutput highs remaining) known hnone table
          reveals entries hguessP f seed hcoord _ log hgood hsigned index κ (leaves κ) _ _
          (htrace _ (SignatureWitness.verification_fors_run f pk forgery.message forgery.signature _
            (Fors.nodeInput_mem f _ index leaves forgery.signature.fors κ 0 forsHeight_pos)))
          (hall κ).1 hm).resolve_left (hrc κ hm)
      have hsib : sib (digestLeaves digest κ) ∈ revealedSet reveals (digestIndex digest) κ := by
        simp only [revealedSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hindex', ← hleavesDef]
        exact hsibRev
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨(forgery, log, true), rfl, Or.inl
        ⟨hvalid, _, hdig, hrec.1, hunsigned, κ, hcontact κ hm, hsib, fun κ' hne => ?_⟩⟩)))
      rcases (hall κ').2 with hcan | hm'
      · exact hcov κ' (hcanonRev κ' hcan)
      · exact (htwo ⟨κ', κ, hne, hm', hm⟩).elim
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨(forgery, log, true), rfl, Or.inr
        ⟨hvalid, _, hdig, hrec.1, hunsigned, fun κ => ?_⟩⟩)))
      rcases (hall κ).2 with hcan | hm
      · exact hcov κ (hcanonRev κ hcan)
      · exact (hone ⟨κ, hm⟩).elim
  · obtain ⟨input, hinput, hmem, hnot⟩ := treeHit_hitA f (truncateHash keyOutput) seed _ hcons hbound pk rfl
      forgery.message forgery.signature j htree
    exact hfirst input hinput hmem (hnot results)
  · generalize hidx : SignatureWitness.index f pk forgery.message forgery.signature = idx at hland hwots
    have hactive : PrunedGraph.KeyActive lay (treeIndexAt idx lay)
        (leafIndexAt idx lay) := ⟨_, hland, rfl, rfl⟩
    have hwordK : SignatureWitness.chosenWord f (truncateHash keyOutput) seed idx lay =
        preparedWord results (lay, treeIndexAt idx lay, leafIndexAt idx lay) := hword (lay, treeIndexAt idx lay, leafIndexAt idx lay) hactive
    unfold SignatureWitness.WotsException at hwots
    have hparam : pk.parameter = truncateHash keyOutput := rfl
    simp only [hidx, hparam] at hwots
    rcases hwots with henc | hleafMatch | hchain
    · obtain ⟨message, counter, hlen, hexempt, hmem, hout, hdecode⟩ := henc
      have hmsg := labelMessage_eq keyOutput fixed highs remaining table f seed hdata
        (lay, treeIndexAt idx lay, leafIndexAt idx lay) hactive
      obtain ⟨input, hinput, hhit⟩ := encodingMatch_hit f (truncateHash keyOutput) seed
        (labelsOf (materialT keyOutput fixed highs remaining table)
          (answersT fixed highs remaining table)) (lay, treeIndexAt idx lay, leafIndexAt idx lay)
        [Wots.encodingInput (truncateHash keyOutput) lay (treeIndexAt idx lay) (leafIndexAt idx lay)
          message counter]
        (by rw [hmsg]; exact ⟨message, counter, hlen, hexempt, List.mem_singleton_self _, hout, hdecode⟩)
      rw [List.mem_singleton] at hinput
      subst hinput
      exact hfirstFull _ hmem hhit.1 hhit.2
        (not_secondOrder _ _ _ _ (fun _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    · obtain ⟨endpoints, hne, hmem, hout⟩ := hleafMatch
      obtain ⟨input, hinput, hhit⟩ := leafOutput_hit f (truncateHash keyOutput) seed _ hcons _ _ _ hactive
        [tweakableHashInput (truncateHash keyOutput) (.leaf lay (treeIndexAt idx lay) (leafIndexAt idx lay))
          (leafPayload endpoints)]
        ⟨endpoints, hne, List.mem_singleton_self _, hout⟩
      rw [List.mem_singleton] at hinput
      subst hinput
      exact hfirst _ hmem hhit
        (not_secondOrder _ _ _ _ (fun _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
    · have hfrontier : ∀ chain, Wots.frontier f (truncateHash keyOutput) lay (treeIndexAt idx lay)
          (leafIndexAt idx lay) (SignatureWitness.chosenWord f (truncateHash keyOutput) seed idx lay)
          (Completeness.otsSecret f (truncateHash keyOutput) lay (treeIndexAt idx lay) (leafIndexAt idx lay)
            seed) chain =
          frontierValue results table (lay, treeIndexAt idx lay, leafIndexAt idx lay) chain := by
        intro chain
        unfold Wots.frontier frontierValue chainValue
        rw [hcoord.1 _ _ _ hactive chain, hwordK]
      have hcontactAt : ∀ chain, Chain.Contact f (truncateHash keyOutput) lay (treeIndexAt idx lay)
          (leafIndexAt idx lay) chain
          (SignatureWitness.chosenWord f (truncateHash keyOutput) seed idx lay chain)
          (Wots.frontier f (truncateHash keyOutput) lay (treeIndexAt idx lay) (leafIndexAt idx lay)
            (SignatureWitness.chosenWord f (truncateHash keyOutput) seed idx lay)
            (Completeness.otsSecret f (truncateHash keyOutput) lay (treeIndexAt idx lay) (leafIndexAt idx lay)
              seed) chain)
          (SignatureWitness.trace f pk forgery.message forgery.signature) →
          ContactAt (truncateHash keyOutput) results table cacheF (lay, treeIndexAt idx lay, leafIndexAt idx lay) chain := by
        rintro chain ⟨step, payload, hstep, hmem, hout⟩
        have hstep' : step.val + 1 = (preparedWord results (lay, treeIndexAt idx lay, leafIndexAt idx lay) chain).val := by
          rw [← hwordK]; exact hstep
        obtain ⟨hne, hc⟩ := hbelow (lay, treeIndexAt idx lay, leafIndexAt idx lay) hactive chain step payload (by omega) (htrace _ hmem)
        exact ⟨step, payload, _, hstep', hne, hc, hout.trans (hfrontier chain)⟩
      rcases hchain with ⟨chain, step, payload, hle, hmem, hhit⟩ |
        ⟨chain, first, second, payload, middle, hfs, hsw, hmem1, hmem2, hmid, hfront⟩ |
        ⟨left, right, hne, hcl, hcr⟩ | ⟨chain, ⟨message, counter, candidate, hmlen, hmemE, hdecode, hneighbor⟩, hcontact⟩
      · obtain ⟨input, hinput, hhit'⟩ := chainOutput_hit f (truncateHash keyOutput) seed _ hcons _ _ _ hactive
          [tweakableHashInput (truncateHash keyOutput)
            (.chain lay (treeIndexAt idx lay) (leafIndexAt idx lay) chain step) (bytesLE hashBytes payload)]
          ⟨chain, step, payload, List.mem_singleton_self _, hhit⟩
        rw [List.mem_singleton] at hinput
        subst hinput
        have hle' : (preparedWord results (lay, treeIndexAt idx lay, leafIndexAt idx lay) chain).val ≤ step.val := by
          rw [← hwordK]; exact hle
        have hns : ¬SecondOrderInput (truncateHash keyOutput) results
            (tweakableHashInput (truncateHash keyOutput)
              (.chain lay (treeIndexAt idx lay) (leafIndexAt idx lay) chain step) (bytesLE hashBytes payload)) :=
          not_secondOrder_chain _ _ (lay, treeIndexAt idx lay, leafIndexAt idx lay) chain step payload ⟨hactive, hle'⟩
        exact hfirst _ hmem hhit' hns
      · have hsw' : second.val + 1 = (preparedWord results (lay, treeIndexAt idx lay, leafIndexAt idx lay) chain).val := by
          rw [← hwordK]; exact hsw
        obtain ⟨-, hc1⟩ := hbelow (lay, treeIndexAt idx lay, leafIndexAt idx lay) hactive chain first payload (by omega) (htrace _ hmem1)
        obtain ⟨-, hc2⟩ := hbelow (lay, treeIndexAt idx lay, leafIndexAt idx lay) hactive chain second middle (by omega) (htrace _ hmem2)
        have hmid' : truncateHash (f (chainInput (truncateHash keyOutput) (lay, treeIndexAt idx lay, leafIndexAt idx lay) chain first
          payload)) = middle := hmid
        refine Or.inr (Or.inl ⟨(lay, treeIndexAt idx lay, leafIndexAt idx lay), hactive, Or.inl ⟨chain, first, second, payload,
          f (chainInput (truncateHash keyOutput) (lay, treeIndexAt idx lay, leafIndexAt idx lay) chain first payload),
          f (chainInput (truncateHash keyOutput) (lay, treeIndexAt idx lay, leafIndexAt idx lay) chain second middle), hfs, hsw', hc1, ?_,
          hfront.trans (hfrontier chain)⟩⟩)
        rw [hmid']
        exact hc2
      · exact Or.inr (Or.inl ⟨(lay, treeIndexAt idx lay, leafIndexAt idx lay), hactive, Or.inr (Or.inr
          ⟨left, right, hne, hcontactAt left hcl, hcontactAt right hcr⟩)⟩)
      · have hmarker : MarkerAt (truncateHash keyOutput) results cacheF (lay, treeIndexAt idx lay, leafIndexAt idx lay) chain :=
          ⟨message, counter, _, candidate, hmlen,
            cached_read keyOutput highs remaining table cacheF f entries hagree hcached _ (htrace _ hmemE)
              (encoding_not_row keyOutput highs table lay _ _ message counter)
              (encoding_not_pair keyOutput highs table lay _ _ message counter),
            hdecode, by rw [← hwordK]; exact hneighbor⟩
        exact Or.inr (Or.inl ⟨(lay, treeIndexAt idx lay, leafIndexAt idx lay), hactive, Or.inr (Or.inl ⟨chain, hcontactAt chain hcontact, hmarker⟩)⟩)

/-- Refined win implication: in every non-stopped lazy run of the rich program from knowledge that
contains the fixed knowledge and otherwise only above-word chain values, a winning outcome yields
the refined bad event of the table. -/
theorem win_implies_badA (hb : 0 < keptHeight topLayer) (adversary : Adversary) (q : Nat) (hq : q < 2 ^ 256)
    (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining))
    (known : HiddenReveal.Knowledge Coordinate)
    (hknownOf : ∀ c v, knownOf fixed c = some v → known c = some v)
    (hknown : ∀ c v, known c = some v →
      knownOf fixed c = some v ∨ AboveWord prepared.1 c)
    (table : HiddenGraph.Table) (htable : tableExtending known table = table)
    (outcome : Outcome) (reveals : List Coordinate) (entries : List (HiddenCost.Entry HashInput))
    (cacheF : QueryCache HashSpec)
    (hstop : some (((some outcome, reveals), entries), cacheF) ∈ support
      (HiddenOutside.stopped (sampleModel keyOutput highs remaining) table
        (HiddenCost.erase (HiddenCost.trace (richProgram (Internalize.internalize adversary) q
          (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining))))
        known prepared.2))
    (hwin : outcomeWins outcome = true) :
    badA keyOutput fixed highs remaining prepared.1 table (((some outcome, reveals), entries), cacheF) := by
  let : ShakeTable := SeedModel.materialTable (materialT keyOutput fixed highs remaining table)
  have htable' : tableExtending (knownOf fixed) table = table := by
    have hag := (ForsPotential.agrees_iff_extending known table).2 htable
    exact (ForsPotential.agrees_iff_extending _ table).1 fun c v hc => hag c v (hknownOf c v hc)
  unfold richProgram at hstop
  obtain ⟨hgrow, hrun, hguess⟩ := lazy_support (sampleModel keyOutput highs remaining) table _
    known prepared.2 cacheF _ entries hstop
  have hguessP := lazy_pairs (sampleModel keyOutput highs remaining) table _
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
  have hagreeAll := sampleFn_final keyOutput fixed highs remaining table htable' cacheF hstruct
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
      (graphCoordinates_T keyOutput fixed highs remaining table htable')
    unfold Assembly.sampleCoordinates at heq
    rwa [heq] at h
  obtain ⟨hverified, htrace, hgood⟩ := rich_support f' table (Internalize.internalize adversary) q
    (truncateHash keyOutput) seed (sampleData keyOutput fixed highs remaining) hdata hcoord
    outcome reveals entries hrun'
  have hsigned := rich_revealed f' table (Internalize.internalize adversary) q (truncateHash keyOutput)
    (sampleData keyOutput fixed highs remaining) outcome reveals entries hrun'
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
  have hword : ∀ key : OtsKey, PrunedGraph.KeyActive key.1 key.2.1 key.2.2 →
      ReferenceChoice.word f' (truncateHash keyOutput) key.1 key.2.1 key.2.2
        (SignatureWitness.keyMessageValue f' (truncateHash keyOutput) seed key) =
      preparedWord prepared.1 key := by
    intro key hactive
    have hmsg : SignatureWitness.keyMessageValue f' (truncateHash keyOutput) seed key =
        keyMessages (sampleData keyOutput fixed highs remaining) key :=
      (hdata.keyMessage key.1 key.2.1 key.2.2 hactive).symm
    unfold ReferenceChoice.word preparedWord
    rw [hmsg, hselection key]
  obtain ⟨forgery, log, verified⟩ := outcome
  simp only [outcomeWins, Bool.and_eq_true, decide_eq_true_eq] at hwin
  obtain ⟨⟨hvalid, hnotContains⟩, rfl⟩ := hwin
  exact badA_of_accepted hb keyOutput fixed highs remaining table htable' prepared.1 cacheF reveals entries
    f' seed hcons hbound hdata hcoord hfull hword hagree hcached known hknown hguess
    hguessP forgery log htrace hgood hsigned hverified.symm hvalid hnotContains

/-! ### Exposed knowledge -/

theorem expose_known_support (fixed : HiddenGraph.Table)
    (results : OtsKey → Option (Counter × Encoding)) (k : HiddenReveal.Knowledge Coordinate)
    (hk : k ∈ support (exposeR (aboveList results) (knownOf fixed))) :
    (∀ c v, knownOf fixed c = some v → k c = some v) ∧
      (∀ c v, k c = some v → knownOf fixed c = some v ∨ AboveWord results c) := by
  obtain ⟨hkeep, hiff⟩ := exposeR_known_all _ _ k hk
  refine ⟨hkeep, fun c v h => ?_⟩
  rcases (hiff c).1 (by rw [h]; exact Option.some_ne_none v) with hn | hc
  · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hn
    exact Or.inl (hw.trans ((hkeep c w hw).symm.trans h))
  · exact Or.inr (mem_aboveList.1 hc)

end leanSphincs.Security.HiddenBridge
