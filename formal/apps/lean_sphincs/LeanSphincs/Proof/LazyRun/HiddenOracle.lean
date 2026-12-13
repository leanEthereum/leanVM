module

public import LeanSphincs.Proof.LazyRun.GraphSampling
public import LeanSphincs.Proof.Reduction.SeedFreeGame

@[expose] public section

/-! The seed-free graph oracle is the hidden-row oracle: WOTS chain rows and FORS leaf rows read
the coordinate table, the canonical input of a FORS node of height 1 (a pair input) is answered by
the pair label, every other input by a structural cache over an independent short-input table. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenBridge

variable [Params]

open Completeness SeedModel Graph Assembly Reduce HiddenGraph Eager

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

/-- WOTS chain steps and FORS leaves are the hidden rows; every other position is structural. -/
def IsRowPosition : Position → Prop
  | .chain .. => True
  | .fleaf .. => True
  | _ => False

/-- The FORS nodes of height 1 are the pair rows: their inputs are two hidden leaf values. -/
def IsPairPosition : Position → Prop
  | .fnode _ _ level _ => level.val = 0
  | _ => False

theorem isPairPosition_pair (index : Index) (κ : FTree) (nd : PairIndex) :
    IsPairPosition (pairPosition index κ nd) := rfl

theorem pairPosition_of_isPair {position : Position} (h : IsPairPosition position) :
    ∃ index κ nd, position = pairPosition index κ nd := by
  cases position with
  | fnode index κ level nd =>
      have hl : level = pairLevel := Fin.ext h
      subst hl
      exact ⟨index, κ, nd, rfl⟩
  | _ => exact h.elim

def structActive (position : Position) : Prop :=
  PrunedGraph.active position ∧ ¬IsRowPosition position ∧ ¬IsPairPosition position

noncomputable def structCache (material : Material) (answers : CanonicalGraphLabels) :
    QueryCache HashSpec :=
  programGraphCache (parameter material) (GraphCorrectness.materialOts material)
    (GraphCorrectness.materialFts material) (graphOrder (structActive))
    (labelsOf material answers) ∅

noncomputable def outsideFn (material : Material) (answers : CanonicalGraphLabels)
    (table : Eager.Table) : HashInput → HashOutput :=
  extend (structCache material answers) table

section Lookup

variable (parameter : PublicParameter)
  (otsSecret : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
  (ftsSecret : ForsSecrets) (labels : CanonicalGraphLabels)

theorem programGraphCache_empty_some (positions : List Position) (position : Position)
    (hmem : position ∈ positions) (bytes : HashInput)
    (heq : bytes = canonicalGraphInput parameter otsSecret ftsSecret position labels) :
    programGraphCache parameter otsSecret ftsSecret positions labels ∅ bytes = some (labels position) := by
  rw [heq]
  exact programGraphCache_label parameter otsSecret ftsSecret labels positions ∅ _ hmem

theorem programGraphCache_empty_none (positions : List Position) (bytes : HashInput)
    (hmiss : ∀ position ∈ positions,
      bytes ≠ canonicalGraphInput parameter otsSecret ftsSecret position labels) :
    programGraphCache parameter otsSecret ftsSecret positions labels ∅ bytes = none := by
  rw [programGraphCache_preserves_other parameter otsSecret ftsSecret labels positions ∅ bytes hmiss]
  rfl

end Lookup

theorem graphFn_eq_answer (material : Material) (answers : CanonicalGraphLabels)
    (table : Eager.Table) :
    graphFn material answers table =
      HiddenGraph.answer (parameter material) (candidateActive)
        (graphCoordinates material answers) (highHalves (labelsOf material answers))
        (fun index κ nd => labelsOf material answers (pairPosition index κ nd))
        (outsideFn material answers table) := by
  funext bytes
  set p := parameter material
  set ots := GraphCorrectness.materialOts material
  set fts := GraphCorrectness.materialFts material
  set labels := labelsOf material answers
  unfold HiddenGraph.answer
  cases hparse : parse p (candidateActive) bytes with
  | none =>
      simp only [Option.elim_none]
      have hcoord : graphCoordinates material answers = coordinates ots fts labels := rfl
      -- only the canonical input of a FORS node of height 1 has a pair answer
      have hpair : (∀ index κ nd, bytes ≠ canonicalGraphInput p ots fts (pairPosition index κ nd) labels) →
          HiddenRows.pairAnswer (rowModel p (candidateActive) (highHalves labels)
            (fun index κ nd => labels (pairPosition index κ nd))) (graphCoordinates material answers) bytes =
              none := by
        intro hne
        by_contra hsome
        obtain ⟨value, hvalue⟩ := Option.ne_none_iff_exists'.mp hsome
        obtain ⟨index, κ, nd, hb, -⟩ := pairAnswer_some hvalue
        exact hne index κ nd (by rw [hb, hcoord, canonicalGraphInput_pair])
      by_cases hex : ∃ position ∈ graphOrder (PrunedGraph.active),
          bytes = canonicalGraphInput p ots fts position labels
      · obtain ⟨position, hmem, heq⟩ := hex
        have hactive := (mem_graphOrder _ _).mp hmem
        have hgraph : graphCache material answers bytes = some (labels position) := by
          simp only [graphCache]
          exact programGraphCache_empty_some p ots fts labels _ position hmem bytes heq
        by_cases hrow : IsRowPosition position
        · exfalso
          have hrow' : ∃ address : Address, address.position = position := by
            cases position with
            | chain lay tree leaf chainIdx step => exact ⟨.chain lay tree leaf chainIdx step, rfl⟩
            | fleaf index κ leaf => exact ⟨.fleaf index κ leaf, rfl⟩
            | _ => exact hrow.elim
          obtain ⟨address, rfl⟩ := hrow'
          have hp := parse_input p (candidateActive)
            (address, coordinates ots fts labels address.inputCoordinate) hactive
          rw [coordinates_input, ← heq, hparse] at hp
          cases hp
        by_cases hpairP : IsPairPosition position
        · obtain ⟨index, κ, nd, rfl⟩ := pairPosition_of_isPair hpairP
          have hpa : HiddenRows.pairAnswer (rowModel p (candidateActive) (highHalves labels)
              (fun index κ nd => labels (pairPosition index κ nd))) (graphCoordinates material answers) bytes =
                some (labels (pairPosition index κ nd)) := by
            rw [heq, canonicalGraphInput_pair, pairAnswer_pairInput, hcoord]
            exact ite_eq_left ⟨rfl, rfl⟩
          rw [hpa]
          simp only [Option.getD_some, graphFn, extend, hgraph]
        · have hstructMem : position ∈ graphOrder (structActive) :=
            (mem_graphOrder _ _).mpr ⟨hactive, hrow, hpairP⟩
          have hstruct : structCache material answers bytes = some (labels position) := by
            simp only [structCache]
            exact programGraphCache_empty_some p ots fts labels _ position hstructMem bytes heq
          rw [hpair fun index κ nd hb => hpairP (by
            rw [not_not.mp fun hne =>
              canonicalGraphInput_separated p ots fts position _ hne labels labels (heq.symm.trans hb)]
            exact isPairPosition_pair index κ nd)]
          simp only [Option.getD_none, graphFn, outsideFn, extend, hgraph, hstruct]
      · push Not at hex
        have hgraph : graphCache material answers bytes = none := by
          simp only [graphCache]
          exact programGraphCache_empty_none p ots fts labels _ bytes hex
        have hstruct : structCache material answers bytes = none := by
          simp only [structCache]
          exact programGraphCache_empty_none p ots fts labels _ bytes (fun position hmem =>
            hex position ((mem_graphOrder _ _).mpr ((mem_graphOrder _ _).mp hmem).1))
        rw [hpair fun index κ nd => hex (pairPosition index κ nd) ((mem_graphOrder _ _).mpr trivial)]
        simp only [Option.getD_none, graphFn, outsideFn, extend, hgraph, hstruct]
  | some query =>
      obtain ⟨address, value⟩ := query
      have hq := (parse_some_iff p (candidateActive) bytes (address, value)).mp hparse
      obtain ⟨rfl, hactive⟩ := hq
      simp only [Option.elim_some]
      have hmem : address.position ∈ graphOrder (PrunedGraph.active) :=
        (mem_graphOrder _ _).mpr hactive
      split_ifs with hvalue
      · simp only [graphFn, extend, graphCache]
        rw [programGraphCache_row_lookup p ots fts labels _ ∅ address hmem value,
          ite_eq_left (show value = coordinates ots fts labels address.inputCoordinate from hvalue)]
        change labels address.position = Prefix.combine (coordinates ots fts labels address.outputCoordinate)
          (highHalves labels address)
        rw [coordinates_outgoing]
        exact (Prefix.combine_split _).symm
      · simp only [graphFn, outsideFn, extend, graphCache, structCache]
        rw [programGraphCache_row_miss p ots fts labels _ ∅ address value hvalue,
          programGraphCache_row_miss p ots fts labels _ ∅ address value hvalue]

/-- Coordinates fixed before the stopped experiment: WOTS chain endpoints and every coordinate at a pruned-away
leaf. The FORS secrets and leaf values are hidden: a signature exposes the secret and the value of an opened
leaf and the value of its sibling. -/
def KnownCoordinate : Coordinate → Prop
  | .chain lay tree leaf _ position => position.val = chainLength - 1 ∨ ¬PrunedGraph.KeyActive lay tree leaf
  | .fors .. => False

noncomputable local instance hiddenSampleCellDecEq : DecidableEq SampleCell := Classical.decEq _

theorem coordinateAtCell_of_cell {coordinate : Coordinate} {cell : SampleCell}
    (h : coordinateCell coordinate = cell) : coordinateAtCell cell = some coordinate := by
  rw [← h, coordinateAtCell_cell]

def CellKnown (cell : SampleCell) : Prop :=
  ∀ coordinate, coordinateCell coordinate = cell → KnownCoordinate coordinate

theorem cellKnown_of_none (cell : SampleCell)
    (h : coordinateAtCell cell = none) : CellKnown cell := by
  intro coordinate hcell
  rw [coordinateAtCell_of_cell hcell] at h
  cases h

theorem cellKnown_struct (position : Position)
    (hrow : ¬IsRowPosition position) : CellKnown (.inr position) := by
  apply cellKnown_of_none
  cases position <;> first | rfl | exact (hrow trivial).elim

theorem cellKnown_last (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chainIdx : ChainIndex) :
    CellKnown (.inr (.chain lay tree leaf chainIdx Position.lastChainStep)) := by
  intro coordinate hcell
  have h := coordinateAtCell_of_cell hcell
  simp only [coordinateAtCell, Option.some.injEq] at h
  subst coordinate
  left
  have := two_le_chainLength
  simp only [Position.lastChainStep]
  omega

theorem cellKnown_surrogate (level : Fin maxLayerHeight) :
    CellKnown (.inl (.inr (.inr level))) :=
  cellKnown_of_none _ rfl

theorem cellKnown_children (position : Position)
    (hrow : ¬IsRowPosition position) (hpair : ¬IsPairPosition position) (child : Position)
    (hchild : child ∈ position.children) :
    CellKnown (.inr child) := by
  cases position with
  | chain => exact (hrow trivial).elim
  | fleaf => exact (hrow trivial).elim
  | leaf lay tree leaf =>
      simp only [Position.children, List.mem_ofFn] at hchild
      obtain ⟨chainIdx, rfl⟩ := hchild
      exact cellKnown_last lay tree leaf chainIdx
  | node lay tree level nodeIdx =>
      simp only [Position.children] at hchild
      split_ifs at hchild <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hchild <;>
        rcases hchild with rfl | rfl <;> exact cellKnown_struct _ (fun h => h)
  | fnode index κ level nd =>
      simp only [Position.children] at hchild
      split_ifs at hchild with hlevel
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hchild
        rcases hchild with rfl | rfl <;> exact cellKnown_struct _ (fun h => h)
      · exact (hpair (Nat.eq_zero_of_not_pos hlevel)).elim
  | froots index =>
      simp only [Position.children, List.mem_ofFn] at hchild
      obtain ⟨κ, rfl⟩ := hchild
      exact cellKnown_struct _ (fun h => h)

theorem pairCell_outside (index : Index) (κ : FTree) (nd : PairIndex) :
    (Sum.inr (pairPosition index κ nd) : SampleCell) ∉ Set.range coordinateCell := by
  rintro ⟨coordinate, hc⟩
  have h := coordinateAtCell_cell coordinate
  rw [hc] at h
  cases h

/-- The label of a FORS node of height 1: a sampled answer outside the coordinate cells. -/
noncomputable def pairLabel (remaining : RemainingOutputs) (index : Index) (κ : FTree) (nd : PairIndex) :
    HashOutput :=
  remaining ⟨.inr (pairPosition index κ nd), pairCell_outside index κ nd⟩

section Split

variable (keyOutput : HashOutput) (highs : CoordinateHighs) (remaining : RemainingOutputs)

noncomputable def splitMaterial (lows : HiddenGraph.Table) : Material :=
  (keyOutput, joinedSecrets (assemble lows highs remaining))

noncomputable def splitAnswers (lows : HiddenGraph.Table) : CanonicalGraphLabels :=
  joinedLabels (assemble lows highs remaining)

theorem assemble_agree (lows lows' : HiddenGraph.Table)
    (hagree : ∀ coordinate, KnownCoordinate coordinate → lows coordinate = lows' coordinate)
    (cell : SampleCell) (hcell : CellKnown cell) :
    assemble lows highs remaining cell = assemble lows' highs remaining cell := by
  by_cases hrange : ∃ coordinate, coordinateCell coordinate = cell
  · obtain ⟨coordinate, rfl⟩ := hrange
    rw [assemble_coordinate, assemble_coordinate, hagree coordinate (hcell coordinate rfl)]
  · push Not at hrange
    have hout : cell ∉ Set.range coordinateCell := by
      rintro ⟨coordinate, hc⟩
      exact hrange coordinate hc
    exact (assemble_remaining lows highs remaining ⟨cell, hout⟩).trans
      (assemble_remaining lows' highs remaining ⟨cell, hout⟩).symm

theorem splitMaterial_parameter (lows : HiddenGraph.Table) :
    parameter (splitMaterial keyOutput highs remaining lows) = truncateHash keyOutput := rfl

theorem labelsOf_agree (lows lows' : HiddenGraph.Table)
    (hagree : ∀ coordinate, KnownCoordinate coordinate →
      lows coordinate = lows' coordinate)
    (position : Position) (hcell : CellKnown (.inr position)) :
    labelsOf (splitMaterial keyOutput highs remaining lows)
        (splitAnswers highs remaining lows) position =
      labelsOf (splitMaterial keyOutput highs remaining lows')
        (splitAnswers highs remaining lows') position := by
  have hsurrogates : GraphCorrectness.materialSurrogates (splitMaterial keyOutput highs remaining lows) =
      GraphCorrectness.materialSurrogates (splitMaterial keyOutput highs remaining lows') := by
    funext level
    exact congrArg truncateHash (assemble_agree highs remaining lows lows' hagree _
      (cellKnown_surrogate level))
  simp only [labelsOf, completedLabels, hsurrogates]
  split
  · exact assemble_agree highs remaining lows lows' hagree _ hcell
  · exact rfl

/-- The label of a FORS node of height 1 does not depend on the coordinate table. -/
theorem labelsOf_pair (lows : HiddenGraph.Table) (index : Index) (κ : FTree) (nd : PairIndex) :
    labelsOf (splitMaterial keyOutput highs remaining lows)
        (splitAnswers highs remaining lows) (pairPosition index κ nd) = pairLabel remaining index κ nd := by
  unfold labelsOf
  rw [completed_active_label _ _ _ _ (show PrunedGraph.active (pairPosition index κ nd) from trivial)]
  exact assemble_remaining lows highs remaining ⟨_, pairCell_outside index κ nd⟩

end Split

theorem programGraphCache_congr (parameter : PublicParameter)
    (otsSecret otsSecret' : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
    (ftsSecret ftsSecret' : ForsSecrets) (positions : List Position)
    (labels labels' : CanonicalGraphLabels) (cache : QueryCache HashSpec)
    (h : ∀ position ∈ positions,
      canonicalGraphInput parameter otsSecret ftsSecret position labels =
        canonicalGraphInput parameter otsSecret' ftsSecret' position labels' ∧
      labels position = labels' position) :
    programGraphCache parameter otsSecret ftsSecret positions labels cache =
      programGraphCache parameter otsSecret' ftsSecret' positions labels' cache := by
  induction positions generalizing cache with
  | nil => rfl
  | cons first rest ih =>
      obtain ⟨hinput, hlabel⟩ := h first List.mem_cons_self
      change programGraphCache parameter otsSecret ftsSecret rest labels
          (cache.cacheQuery (canonicalGraphInput parameter otsSecret ftsSecret first labels) (labels first)) =
        programGraphCache parameter otsSecret' ftsSecret' rest labels'
          (cache.cacheQuery (canonicalGraphInput parameter otsSecret' ftsSecret' first labels') (labels' first))
      rw [hinput, hlabel]
      exact ih _ (fun position hp => h position (List.mem_cons_of_mem _ hp))

theorem canonicalGraphInput_struct (parameter : PublicParameter)
    (otsSecret otsSecret' : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
    (ftsSecret ftsSecret' : ForsSecrets) (position : Position)
    (labels labels' : CanonicalGraphLabels) (hrow : ¬IsRowPosition position)
    (hchildren : ∀ child ∈ position.children, labels child = labels' child) :
    canonicalGraphInput parameter otsSecret ftsSecret position labels =
      canonicalGraphInput parameter otsSecret' ftsSecret' position labels' := by
  have hmap := List.map_congr_left (f := fun child => truncateHash (labels child))
    (g := fun child => truncateHash (labels' child))
    (fun child hchild => congrArg truncateHash (hchildren child hchild))
  unfold canonicalGraphInput
  congr 2
  cases position with
  | chain => exact (hrow trivial).elim
  | fleaf => exact (hrow trivial).elim
  | _ => exact hmap

section Split

variable (keyOutput : HashOutput) (highs : CoordinateHighs) (remaining : RemainingOutputs)

theorem structCache_agree (lows lows' : HiddenGraph.Table)
    (hagree : ∀ coordinate, KnownCoordinate coordinate →
      lows coordinate = lows' coordinate) :
    structCache (splitMaterial keyOutput highs remaining lows) (splitAnswers highs remaining lows) =
      structCache (splitMaterial keyOutput highs remaining lows') (splitAnswers highs remaining lows') := by
  unfold structCache
  simp only [splitMaterial_parameter]
  apply programGraphCache_congr
  intro position hmem
  obtain ⟨-, hrow, hpairP⟩ := (mem_graphOrder _ _).mp hmem
  refine ⟨canonicalGraphInput_struct _ _ _ _ _ _ _ _ hrow fun child hchild => ?_, ?_⟩
  · exact labelsOf_agree keyOutput highs remaining lows lows' hagree child
      (cellKnown_children position hrow hpairP child hchild)
  · exact labelsOf_agree keyOutput highs remaining lows lows' hagree position
      (cellKnown_struct position hrow)

theorem publicData_congr (labels labels' : CanonicalGraphLabels)
    (h : ∀ position, ¬IsRowPosition position → labels position = labels' position) :
    GraphView.publicData labels = GraphView.publicData labels' := by
  have htree : ∀ lay tree level hlevel index,
      labels (GraphCorrectness.treePosition lay tree level hlevel index) =
        labels' (GraphCorrectness.treePosition lay tree level hlevel index) := by
    intro lay tree level hlevel index
    apply h
    cases level <;> simp [GraphCorrectness.treePosition, IsRowPosition]
  have hfors : ∀ index κ level hlevel nd,
      labels (GraphCorrectness.forsPosition index κ (level + 1) hlevel nd) =
        labels' (GraphCorrectness.forsPosition index κ (level + 1) hlevel nd) := by
    intro index κ level hlevel nd
    apply h
    simp [GraphCorrectness.forsPosition, IsRowPosition]
  unfold GraphView.publicData
  congr 1
  · rw [htree]
  · funext index
    unfold GraphCorrectness.keyLabels
    rw [h (.froots index) (fun h => h)]
  · funext lay tree
    rw [htree]
  · funext lay tree leaf level
    rw [htree]
  · funext index κ leaf level
    by_cases hz : level.val = 0
    · rw [ite_eq_left hz, ite_eq_left hz]
    · rw [ite_eq_right hz, ite_eq_right hz]
      obtain ⟨k, hk⟩ : ∃ k, level.val = k + 1 := ⟨level.val - 1, by omega⟩
      have h1 := hfors index κ k (hk ▸ Nat.le_of_lt level.isLt)
      simp only [hk]
      rw [h1]

theorem publicData_agree (lows lows' : HiddenGraph.Table)
    (hagree : ∀ coordinate, KnownCoordinate coordinate →
      lows coordinate = lows' coordinate) :
    GraphView.publicData (labelsOf (splitMaterial keyOutput highs remaining lows)
      (splitAnswers highs remaining lows)) =
    GraphView.publicData (labelsOf (splitMaterial keyOutput highs remaining lows')
      (splitAnswers highs remaining lows')) :=
  publicData_congr _ _ fun position hrow =>
    labelsOf_agree keyOutput highs remaining lows lows' hagree position
      (cellKnown_struct position hrow)

theorem highHalves_split (lows : HiddenGraph.Table) (address : Address)
    (hactive : candidateActive address) :
    highHalves (labelsOf (splitMaterial keyOutput highs remaining lows)
      (splitAnswers highs remaining lows)) address = highs address.outputCoordinate := by
  unfold labelsOf
  rw [completed_row_high _ _ _ address hactive]
  exact highHalves_assemble lows highs remaining address

end Split

theorem answer_congr_high (parameter : PublicParameter) (active : Address → Prop)
    (table : HiddenGraph.Table) (high high' : Address → Prefix.High)
    (label : Index → FTree → PairIndex → HashOutput) (outside : HashInput → HashOutput)
    (h : ∀ address, active address → high address = high' address) :
    HiddenGraph.answer parameter active table high label outside =
      HiddenGraph.answer parameter active table high' label outside := by
  funext bytes
  unfold HiddenGraph.answer
  cases hparse : parse parameter active bytes with
  | none => rfl
  | some query =>
      have hactive := ((parse_some_iff parameter active bytes query).mp hparse).2
      simp only [Option.elim_some, h query.1 hactive]

/-- Chain coordinates above a pruned-away leaf's secret are masked to zero by preparation. -/
def Masked : Coordinate → Prop
  | .chain lay tree leaf _ position => position.val ≠ 0 ∧ ¬PrunedGraph.KeyActive lay tree leaf
  | _ => False

theorem known_of_masked (coordinate : Coordinate)
    (h : Masked coordinate) : KnownCoordinate coordinate := by
  cases coordinate with
  | chain lay tree leaf chainIdx position => exact Or.inr h.2
  | fors => exact h.elim

noncomputable def masked (lows : HiddenGraph.Table) : HiddenGraph.Table :=
  fun coordinate => if Masked coordinate then 0 else lows coordinate

/-- Known coordinates hold the fixed table; all others come from the fresh table. -/
noncomputable def mix (fixed fresh : HiddenGraph.Table) : HiddenGraph.Table :=
  fun coordinate => if KnownCoordinate coordinate then fixed coordinate else fresh coordinate

noncomputable def knownOf (fixed : HiddenGraph.Table) :
    HiddenReveal.Knowledge Coordinate :=
  QueryCache.ofFn fun coordinate => if KnownCoordinate coordinate then some (masked fixed coordinate)
    else none

theorem knownOf_ne_none_iff (fixed : HiddenGraph.Table) (c : Coordinate) :
    knownOf fixed c ≠ none ↔ KnownCoordinate c := by
  simp only [knownOf, QueryCache.ofFn_apply]
  by_cases h : KnownCoordinate c <;> simp [h]

theorem mix_known (fixed fresh : HiddenGraph.Table) (coordinate : Coordinate)
    (h : KnownCoordinate coordinate) : mix fixed fresh coordinate = fixed coordinate := by
  simp [mix, h]

theorem masked_mix (fixed fresh : HiddenGraph.Table) :
    masked (mix fixed fresh) = tableExtending (knownOf fixed) fresh := by
  funext coordinate
  simp only [masked, mix, tableExtending, knownOf, QueryCache.ofFn_apply]
  by_cases hknown : KnownCoordinate coordinate
  · simp [hknown]
  · have hmask : ¬Masked coordinate := fun h => hknown (known_of_masked _ h)
    simp [hknown, hmask]

section Split

variable (keyOutput : HashOutput) (highs : CoordinateHighs) (remaining : RemainingOutputs)

theorem graphCoordinates_split (lows : HiddenGraph.Table) :
    graphCoordinates (splitMaterial keyOutput highs remaining lows) (splitAnswers highs remaining lows) =
      masked lows := by
  funext coordinate
  have hcoord := congrFun (coordinates_assemble lows highs remaining) coordinate
  unfold graphCoordinates masked labelsOf
  cases coordinate with
  | chain lay tree leaf chainIdx position =>
      by_cases hzero : position.val = 0
      · have hm : ¬Masked (.chain lay tree leaf chainIdx position) :=
          fun h => h.1 hzero
        rw [ite_eq_right hm, ← hcoord]
        simp only [HiddenGraph.coordinates, dite_eq_left hzero]
        rfl
      · by_cases hland : PrunedGraph.KeyActive lay tree leaf
        · have hm : ¬Masked (.chain lay tree leaf chainIdx position) :=
            fun h => h.2 hland
          rw [ite_eq_right hm, ← hcoord]
          simp only [HiddenGraph.coordinates, dite_eq_right hzero]
          rw [completed_active_label _ _ _ _ hland]
          rfl
        · have hm : Masked (.chain lay tree leaf chainIdx position) :=
            ⟨hzero, hland⟩
          rw [ite_eq_left hm]
          simp only [HiddenGraph.coordinates, dite_eq_right hzero, completedLabels]
          rw [ite_eq_right (fun hmem => hland ((mem_graphOrder _ _).mp hmem))]
          simp only [PrunedGraph.initialLabels, PrunedGraph.boundary]
          rfl
  | fors index κ leaf position =>
      rw [ite_eq_right (show ¬Masked (.fors index κ leaf position) from
        fun h => h), ← hcoord]
      by_cases hzero : position.val = 0
      · simp only [HiddenGraph.coordinates, ite_eq_left hzero]
        rfl
      · simp only [HiddenGraph.coordinates, ite_eq_right hzero]
        rw [completed_active_label _ _ _ _ trivial]
        rfl

theorem mix_agree (fixed fresh : HiddenGraph.Table) (coordinate : Coordinate)
    (h : KnownCoordinate coordinate) :
    mix fixed fresh coordinate = fixed coordinate :=
  mix_known fixed fresh coordinate h

/-- The seed-free run at a mixed table is the hidden-row run whose table completes the known
coordinates of the fixed table with the fresh one. -/
theorem seedFreeRun_mix (adversary : Adversary) (q : Nat)
    (fixed fresh : HiddenGraph.Table) (table : Eager.Table) :
    seedFreeRun adversary q
        (splitMaterial keyOutput highs remaining (mix fixed fresh))
        (splitAnswers highs remaining (mix fixed fresh)) table =
      Stop.costRun
        (HiddenGraph.answer (truncateHash keyOutput) (candidateActive)
          (tableExtending (knownOf fixed) fresh)
          (fun address => highs address.outputCoordinate)
          (pairLabel remaining)
          (outsideFn (splitMaterial keyOutput highs remaining fixed)
            (splitAnswers highs remaining fixed) table))
        (tableExtending (knownOf fixed) fresh)
        (HiddenCost.cap (GraphView.costGame (truncateHash keyOutput)
          (GraphView.publicData (labelsOf (splitMaterial keyOutput highs remaining fixed)
            (splitAnswers highs remaining fixed))) adversary) q) := by
  have hagree := mix_agree (fixed := fixed) (fresh := fresh)
  unfold seedFreeRun
  rw [graphFn_eq_answer, graphCoordinates_split, masked_mix, splitMaterial_parameter,
    publicData_agree keyOutput highs remaining _ fixed hagree]
  rw [answer_congr_high _ _ _ _ (fun address => highs address.outputCoordinate) _ _
    (fun address hactive => highHalves_split keyOutput highs remaining _ address hactive)]
  have hlabel : (fun index κ nd => labelsOf (splitMaterial keyOutput highs remaining (mix fixed fresh))
      (splitAnswers highs remaining (mix fixed fresh)) (pairPosition index κ nd)) = pairLabel remaining := by
    funext index κ nd
    exact labelsOf_pair keyOutput highs remaining _ index κ nd
  rw [hlabel]
  unfold outsideFn
  rw [structCache_agree keyOutput highs remaining _ fixed hagree]

end Split

end leanSphincs.Security.HiddenBridge
