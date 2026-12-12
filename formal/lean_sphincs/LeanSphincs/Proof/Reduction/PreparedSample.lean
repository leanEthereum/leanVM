module

public import LeanSphincs.Proof.Reduction.EagerOracle
public import LeanSphincs.Proof.GraphView.Correctness
public import LeanSphincs.Proof.GraphView.HashCalls
public import LeanSphincs.Proof.LazyRun.GraphRows

@[expose] public section

/-! One sample of the short-query experiment: independent seed material and `SK.prf`, canonical graph
labels and a uniform table on the other short inputs give a prepared cache and a fixed answer function. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.Assembly

variable [Params] [ShakeTable]

open Completeness SeedCoupling Internalize Eager Short SeedModel Graph

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

omit [ShakeTable] in
theorem OnlyW.counted {α : Type} (selected : OracleWorld.Domain → Prop) [DecidablePred selected]
    (oa : OracleComp OracleWorld α) (h : OnlyW oa) :
    OnlyW (QueryCap.counted selected oa) := by
  induction oa using OracleComp.inductionOn with
  | pure value => exact OnlyW.pure' _
  | query_bind input next ih =>
      rw [OnlyW, isQueryBoundP_query_bind_iff] at h
      rw [QueryCap.counted_query_bind, OnlyW, isQueryBoundP_query_bind_iff]
      refine ⟨h.1, fun answer => ?_⟩
      have hnext : OnlyW (next answer) := by
        have := h.2 answer
        split at this <;> simpa [OnlyW] using this
      have hbind : OnlyW (QueryCap.counted selected (next answer) >>= fun result =>
          (pure (result.1, (if selected input then 1 else 0) + result.2) :
            OracleComp OracleWorld (α × Nat))) :=
        OnlyW.bind (ih answer hnext) (fun _ => OnlyW.pure' _)
      split <;> simpa [OnlyW] using hbind

omit [ShakeTable] in
theorem evalDistEq_pure {m₁ m₂ : Type → Type} [Monad m₁] [LawfulMonad m₁] [Monad m₂] [LawfulMonad m₂]
    [EvalDistSemantics m₁] [LawfulEvalDistSemantics m₁] [EvalDistSemantics m₂]
    [LawfulEvalDistSemantics m₂] {α : Type} (value : α) :
    (pure value : m₁ α) =ᵈ (pure value : m₂ α) := EvalDistEq.of_forall_prEvent_eq fun p => by
  classical
  rw [prEvent_pure, prEvent_pure]

omit [ShakeTable] in
theorem evalDistEq_unifQuery_pmf (draw : ℕ) :
    (liftM (unifSpec.query draw) : ProbComp _) =ᵈ Cslib.Probability.PMF.uniformOfFintype (Fin (draw + 1)) := by
  refine evalDistEq_iff_forall_prEvent_eq_output.mpr fun x => ?_
  rw [OracleComp.prEvent_liftM_query_eq_card_div, PMF.probOutput_eq_apply, Cslib.Probability.PMF.uniformOfFintype_apply,
    Finset.filter_eq' Finset.univ x]
  simp

omit [ShakeTable] in
theorem evalDist_simulateQ_congr {ι : Type} {spec : OracleSpec ι} {m₁ m₂ : Type → Type}
    [Monad m₁] [LawfulMonad m₁] [Monad m₂] [LawfulMonad m₂]
    [EvalDistSemantics m₁] [LawfulEvalDistSemantics m₁] [EvalDistSemantics m₂]
    [LawfulEvalDistSemantics m₂]
    (impl₁ : QueryImpl spec m₁) (impl₂ : QueryImpl spec m₂)
    (h : ∀ input, impl₁ input =ᵈ impl₂ input) {α : Type} (oa : OracleComp spec α) :
    simulateQ impl₁ oa =ᵈ simulateQ impl₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure value => simpa only [simulateQ_pure] using evalDistEq_pure value
  | query_bind input next ih =>
      rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query]
      exact (h input).bind ih

omit [ShakeTable] in
theorem evalDist_fixedRom_eq_fixedHashWorld (f : HashInput → HashOutput) {α : Type}
    (oa : OracleComp OracleWorld α) :
    simulateQ (fixedRom f) oa =ᵈ simulateQ (Prefix.fixedHashWorld f) oa := by
  refine evalDist_simulateQ_congr _ _ (fun input => ?_) oa
  cases input with
  | inl draw =>
      exact evalDistEq_unifQuery_pmf draw
  | inr bytes =>
      simp [fixedRom, Prefix.fixedHashWorld]
      exact evalDistEq_pure (m₁ := ProbComp) (m₂ := PMF) (f bytes)

/-- Canonical labels completed from independent answers and the boundary surrogates. -/
noncomputable def labelsOf (material : Material) (answers : CanonicalGraphLabels) : CanonicalGraphLabels :=
  completedLabels (graphOrder (PrunedGraph.active))
    (PrunedGraph.initialLabels (GraphCorrectness.materialSurrogates material)) answers

/-- The prepared cache: every active canonical graph response. Nothing of it depends on the seed. -/
noncomputable def preparedCache (material : Material)
    (answers : CanonicalGraphLabels) : QueryCache HashSpec :=
  programGraphCache (parameter material) (GraphCorrectness.materialOts material)
    (GraphCorrectness.materialFts material) (graphOrder (PrunedGraph.active))
    (labelsOf material answers) ∅

omit [ShakeTable] in
theorem extend_cached {cache : QueryCache HashSpec} {table : Eager.Table} {input : HashInput}
    {answer : HashOutput} (h : cache input = some answer) : extend cache table input = answer := by
  simp [extend, h]

omit [ShakeTable] in
theorem preparedCache_other (material : Material)
    (answers : CanonicalGraphLabels)
    (input : HashInput) (hmiss : ∀ position, input ≠ canonicalGraphInput (parameter material)
      (GraphCorrectness.materialOts material) (GraphCorrectness.materialFts material) position
      (labelsOf material answers)) :
    preparedCache material answers input = none :=
  HiddenGraph.programGraphCache_preserves_other _ _ _ _ _ _ _ (fun position _ => hmiss position)

omit [ShakeTable] in
theorem preparedCache_label (material : Material)
    (answers : CanonicalGraphLabels)
    (position : Position) (hactive : PrunedGraph.active position) :
    preparedCache material answers (canonicalGraphInput (parameter material)
      (GraphCorrectness.materialOts material) (GraphCorrectness.materialFts material) position
      (labelsOf material answers)) = some (labelsOf material answers position) :=
  HiddenGraph.programGraphCache_label _ _ _ _ _ _ _ ((mem_graphOrder _ _).2 hactive)

noncomputable def sampleFn (material : Material) (answers : CanonicalGraphLabels)
    (table : Eager.Table) : QueryImpl HashSpec Id :=
  fun input => extend (preparedCache material answers) table input

theorem sample_consistent (material : Material) (seed : MasterSeed) (answers : CanonicalGraphLabels)
    (table : Eager.Table) (htable : TableAgreement seed material) :
    GraphCorrectness.Consistent (sampleFn material answers table) (parameter material)
      seed
      (labelsOf material answers) := by
  intro position hactive
  rw [← GraphCorrectness.materialOts_eq _ seed material htable,
    ← GraphCorrectness.materialFts_eq _ seed material htable]
  exact (extend_cached (preparedCache_label material answers position hactive)).symm

theorem sample_boundary (material : Material) (seed : MasterSeed) (answers : CanonicalGraphLabels)
    (htable : TableAgreement seed material) :
    GraphCorrectness.BoundaryCorrect (parameter material)
      seed
      (labelsOf material answers) := by
  intro position value hboundary
  rw [← GraphCorrectness.materialSurrogates_eq seed material htable] at hboundary
  have hinactive := PrunedGraph.boundary_inactive _ position value hboundary
  have hnot : position ∉ graphOrder (PrunedGraph.active) :=
    fun hmem => hinactive ((mem_graphOrder _ _).1 hmem)
  simp only [labelsOf, completedLabels, hnot, ↓reduceIte]
  exact PrunedGraph.initialLabels_boundary _ position value hboundary

/-- Coordinates of one sample, read from its answer function. -/
noncomputable def sampleCoordinates (material : Material) (seed : MasterSeed)
    (answers : CanonicalGraphLabels) (table : Eager.Table) : HiddenGraph.Table :=
  HiddenGraph.coordinates
    (GraphCorrectness.otsSecrets (sampleFn material answers table) (parameter material) seed)
    (GraphCorrectness.ftsSecrets (sampleFn material answers table) (parameter material) seed)
    (labelsOf material answers)

omit [ShakeTable] in
theorem fixedHashWorld_countHashQueries (f : QueryImpl HashSpec Id) {α : Type}
    (oa : OracleComp OracleWorld α) :
    simulateQ (Prefix.fixedHashWorld f) (countHashQueries oa) =
      (simulateQ (Prefix.fixedWorldCost f) oa).run := by
  rw [countHashQueries, QueryCap.simulate_withCost]
  congr 2
  funext input
  cases input <;> simp only [Prefix.fixedWorldCost, QueryImpl.withAddCost_apply] <;> rfl

end leanSphincs.Security.Assembly
