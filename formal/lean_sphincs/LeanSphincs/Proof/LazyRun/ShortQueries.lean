module

public import LeanSphincs.Proof.LazyRun.OutsideTable
public import LeanSphincs.Proof.Reduction.SeedFreeGame

@[expose] public section

section

/-! The graph-view cost program of an internalized adversary queries only short ordinary
inputs, and so do its capped, traced and erased forms. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenBridge

variable [Params] [ShakeTable]

open Short Internalize GraphView HiddenCost Concrete

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

def LongCost : CostSpec.Domain → Prop
  | .inl (.inr (.inl bytes)) => ¬IsShort bytes
  | _ => False

/-- Every ordinary query of a cost program is short. -/
def OnlyC {α : Type} (computation : OracleComp CostSpec α) : Prop :=
  computation.IsQueryBoundP LongCost 0

omit [ShakeTable] in
theorem OnlyC.pure' {α : Type} (value : α) : OnlyC (pure value : OracleComp CostSpec α) := trivial

omit [ShakeTable] in
theorem OnlyC.bind {α β : Type} {oa : OracleComp CostSpec α} {next : α → OracleComp CostSpec β}
    (h : OnlyC oa) (hnext : ∀ value, OnlyC (next value)) : OnlyC (oa >>= next) := by
  have := isQueryBoundP_bind (n := 0) (m := 0) h (fun value _ => hnext value)
  simpa [OnlyC] using this

omit [ShakeTable] in
theorem OnlyC.map {α β : Type} {oa : OracleComp CostSpec α} (f : α → β) (h : OnlyC oa) :
    OnlyC (f <$> oa) := by
  rw [OnlyC, isQueryBoundP_map_iff]
  exact h

omit [ShakeTable] in
theorem OnlyC.query {input : CostSpec.Domain} (h : ¬LongCost input) :
    OnlyC (liftM (CostSpec.query input) : OracleComp CostSpec _) := by
  rw [OnlyC, isQueryBoundP_query_iff]
  intro hlong
  exact absurd hlong h

omit [ShakeTable] in
theorem OnlyC.liftHash {α : Type} {oa : OracleComp HashSpec α} (h : Short.Only oa) :
    OnlyC (liftM oa : OracleComp CostSpec α) := by
  induction oa using OracleComp.inductionOn with
  | pure value => exact OnlyC.pure' _
  | query_bind input next ih =>
      rw [Short.Only, isQueryBoundP_query_bind_iff] at h
      rw [liftM_bind]
      refine OnlyC.bind ?_ (fun answer => ih answer ?_)
      · change OnlyC (liftM (CostSpec.query (.inl (.inr (.inl input)))) : OracleComp CostSpec _)
        apply OnlyC.query
        intro hlong
        rcases h.1 with hshort | hzero
        · exact hshort hlong
        · omega
      · have hnext := h.2 answer
        split at hnext <;> simpa [Short.Only] using hnext

omit [ShakeTable] in
theorem OnlyC.liftProb {α : Type} (oa : ProbComp α) : OnlyC (liftM oa : OracleComp CostSpec α) := by
  induction oa using OracleComp.inductionOn with
  | pure value => exact OnlyC.pure' _
  | query_bind input next ih =>
      rw [liftM_bind]
      refine OnlyC.bind ?_ ih
      change OnlyC (liftM (CostSpec.query (.inl (.inl input))) : OracleComp CostSpec _)
      exact OnlyC.query (fun h => h)

omit [ShakeTable] in
theorem OnlyC.tick (amount : Nat) :
    OnlyC (HiddenCost.tick (D := HashInput) (R := HashOutput) (ι := HiddenGraph.Coordinate) amount) :=
  OnlyC.query (fun h => h)

omit [ShakeTable] in
theorem OnlyC.reveal (coordinate : HiddenGraph.Coordinate) :
    OnlyC (HiddenCost.reveal (D := HashInput) (R := HashOutput) coordinate) :=
  OnlyC.query (fun h => h)

omit [ShakeTable] in
theorem OnlyC.sequenceFin {α : Type} {n : Nat} (computation : Fin n → OracleComp CostSpec α)
    (h : ∀ index, OnlyC (computation index)) : OnlyC (Concrete.sequenceFin computation) := by
  induction n with
  | zero => exact OnlyC.pure' _
  | succ n ih =>
      rw [Concrete.sequenceFin]
      exact OnlyC.bind (h 0) (fun _ => OnlyC.bind (ih _ fun index => h index.succ) (fun _ => OnlyC.pure' _))

omit [ShakeTable] in
theorem OnlyC.writerLift {α : Type} {oa : OracleComp CostSpec α} (h : OnlyC oa) :
    OnlyC (liftM oa : WriterT (QueryLog SigningSpec) (OracleComp CostSpec) α).run := by
  rw [WriterT.run_liftM]
  exact OnlyC.map _ h

omit [ShakeTable] in
theorem Only.search (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (hmsg : Short.ShortMessage message) : ∀ attempts start,
    Short.Only (ReferenceChoice.search parameter lay tree leaf message attempts start)
  | 0, _ => Short.Only.pure' _
  | attempts + 1, start => by
      rw [ReferenceChoice.search]
      refine Short.Only.bind (Short.Only.encode _ _ _ _ _ hmsg _) (fun found => ?_)
      cases found with
      | none => exact Only.search parameter lay tree leaf message hmsg attempts (start + 1)
      | some _ => exact Short.Only.pure' _

omit [ShakeTable] in
theorem onlyC_query_bind {α : Type} {input : CostSpec.Domain} {next : CostSpec.Range input → OracleComp CostSpec α}
    (h : OnlyC (liftM (CostSpec.query input) >>= next)) :
    ¬LongCost input ∧ ∀ value, OnlyC (next value) := by
  rw [OnlyC, isQueryBoundP_query_bind_iff] at h
  refine ⟨fun hlong => ?_, fun value => ?_⟩
  · rcases h.1 with hnot | hzero
    · exact hnot hlong
    · omega
  · have := h.2 value
    split at this <;> simpa [OnlyC] using this

omit [ShakeTable] in
theorem OnlyC.cap {α : Type} {computation : OracleComp CostSpec α} (h : OnlyC computation) (budget : Nat) :
    OnlyC (HiddenCost.cap computation budget) := by
  induction computation using OracleComp.inductionOn generalizing budget with
  | pure value => exact OnlyC.pure' _
  | query_bind input next ih =>
      obtain ⟨hinput, hnext⟩ := onlyC_query_bind h
      rw [Stop.cap_query_bind']
      split
      · exact OnlyC.bind (OnlyC.query hinput) (fun value => ih value (hnext value) _)
      · exact OnlyC.pure' _

omit [ShakeTable] in
theorem OnlyC.trace {α : Type} {computation : OracleComp CostSpec α} (h : OnlyC computation) :
    OnlyC (HiddenCost.trace computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact OnlyC.pure' _
  | query_bind input next ih =>
      obtain ⟨hinput, hnext⟩ := onlyC_query_bind h
      rw [HiddenCost.trace_query_bind]
      exact OnlyC.bind (OnlyC.query hinput) (fun value => OnlyC.map _ (ih value (hnext value)))

omit [ShakeTable] in
theorem OnlyC.erase {α : Type} {computation : OracleComp CostSpec α} (h : OnlyC computation) :
    OnlyShort (HiddenCost.erase computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp [OnlyShort, HiddenCost.erase]
  | query_bind input next ih =>
      obtain ⟨hinput, hnext⟩ := onlyC_query_bind h
      have hbind : OnlyShort (HiddenCost.eraseQuery input >>= fun value => HiddenCost.erase (next value)) := by
        have hfirst : OnlyShort (HiddenCost.eraseQuery (D := HashInput) (R := HashOutput)
            (ι := HiddenGraph.Coordinate) input) := by
          rcases input with source | amount
          · change OnlyShort (liftM ((HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate).query
              source) : OracleComp _ _)
            rw [OnlyShort, isQueryBoundP_query_iff]
            intro hlong
            rcases source with draw | (bytes | coordinate)
            · exact hlong.elim
            · exact (hinput hlong).elim
            · exact hlong.elim
          · exact (trivial : (pure () : OracleComp (HiddenRows.SourceSpec HashInput HashOutput
              HiddenGraph.Coordinate) Unit).IsQueryBoundP LongSource 0)
        have := isQueryBoundP_bind (n := 0) (m := 0) hfirst (fun value _ => ih value (hnext value))
        simpa [OnlyShort] using this
      simpa only [HiddenCost.erase, simulateQ_bind, simulateQ_spec_query] using hbind


attribute [local irreducible] ReferenceChoice.search encodingAttemptLimit digestAttemptLimit
  Concrete.messageDigest Concrete.messageDigestCall

omit [ShakeTable] in
theorem OnlyC.treeCostSource (data : PublicData) (index : Index) (κ : FTree) (leaf : FLeaf) :
    OnlyC (GraphView.treeCostSource data index κ leaf) := by
  unfold GraphView.treeCostSource
  exact OnlyC.bind (OnlyC.sequenceFin _ fun _ => OnlyC.reveal _) (fun _ => OnlyC.pure' _)

omit [ShakeTable] in
theorem OnlyC.sequenceDep : ∀ {n : Nat} {α : Fin n → Type}
    {computation : (i : Fin n) → OracleComp CostSpec (Option (α i))}, (∀ i, OnlyC (computation i)) →
      OnlyC (Concrete.sequenceDep computation)
  | 0, _, _, _ => OnlyC.pure' _
  | _ + 1, α, computation, h => by
      unfold Concrete.sequenceDep
      refine OnlyC.bind (h 0) (fun head => ?_)
      rcases head with _ | head
      · exact OnlyC.pure' _
      · refine OnlyC.bind (OnlyC.sequenceDep (α := fun i => α i.succ) fun i => h i.succ) (fun tail => ?_)
        rcases tail with _ | tail <;> exact OnlyC.pure' _

omit [ShakeTable] in
theorem shortMessage_keyMessage (data : PublicData) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    Short.ShortMessage (data.keyMessage lay tree leaf) := by
  unfold PublicData.keyMessage
  split
  · exact Short.shortMessage_root _
  · exact Short.shortMessage_root _

omit [ShakeTable] in
theorem OnlyC.layerCostSearch (parameter : PublicParameter) (data : PublicData) (index : Index)
    (lay : Layer) : OnlyC (GraphView.layerCostSearch parameter data index lay) := by
  unfold GraphView.layerCostSearch GraphView.layerSearch
  refine OnlyC.bind (OnlyC.tick _) (fun _ => ?_)
  refine OnlyC.bind (OnlyC.liftHash (Only.search _ _ _ _ _ (shortMessage_keyMessage _ _ _ _) _ _))
    (fun found => ?_)
  rcases found with _ | pair
  · exact OnlyC.pure' _
  · exact OnlyC.bind (OnlyC.tick _) (fun _ => OnlyC.pure' _)

omit [ShakeTable] in
theorem OnlyC.finishCostSource (parameter : PublicParameter) (data : PublicData) (message : Message)
    (randomness : Randomness) : OnlyC (GraphView.finishCostSource parameter data message randomness) := by
  unfold GraphView.finishCostSource
  refine OnlyC.bind (OnlyC.liftHash (Short.Only.messageDigest _ _ _ _)) (fun digest => ?_)
  refine OnlyC.bind (OnlyC.tick _) (fun _ => ?_)
  refine OnlyC.bind (OnlyC.sequenceDep fun lay => OnlyC.layerCostSearch _ _ _ lay) (fun found => ?_)
  rcases found with _ | found
  · exact OnlyC.pure' _
  · refine OnlyC.bind (OnlyC.sequenceFin _ fun _ => OnlyC.sequenceFin _ fun _ => OnlyC.reveal _)
      (fun _ => ?_)
    exact OnlyC.bind (OnlyC.sequenceFin _ fun _ => OnlyC.treeCostSource _ _ _ _) (fun _ => OnlyC.pure' _)

omit [ShakeTable] in
theorem OnlyC.signCostSourceLoop (parameter : PublicParameter) (data : PublicData) (message : Message) :
    ∀ attempts randomness,
      OnlyC (GraphView.signCostSourceLoop parameter data message attempts randomness)
  | 0, _ => OnlyC.pure' _
  | attempts + 1, randomness => by
      rw [GraphView.signCostSourceLoop]
      refine OnlyC.bind (OnlyC.liftHash (Short.Only.messageDigestCall _ _ _ _)) (fun first => ?_)
      split
      · exact OnlyC.finishCostSource _ _ _ _
      · exact OnlyC.signCostSourceLoop parameter data message attempts (randomness + 1)

omit [ShakeTable] in
theorem OnlyC.signCostSource (parameter : PublicParameter) (data : PublicData) (message : Message) :
    OnlyC (GraphView.signCostSource parameter data message) := by
  unfold GraphView.signCostSource
  exact OnlyC.bind (OnlyC.liftProb _) (fun _ => OnlyC.signCostSourceLoop parameter data message _ _)

omit [ShakeTable] in
theorem OnlyC.costInteraction (parameter : PublicParameter) (data : PublicData) {β : Type}
    (M : OracleComp AdvSpec β) (h : OnlyAdv M) :
    OnlyC (simulateQ (costInteraction parameter data) M).run := by
  induction M using OracleComp.inductionOn with
  | pure value => exact OnlyC.pure' _
  | query_bind input next ih =>
      rw [OnlyAdv, isQueryBoundP_query_bind_iff] at h
      have hnext : ∀ answer, OnlyAdv (next answer) := fun answer => by
        have := h.2 answer
        split at this <;> simpa [OnlyAdv] using this
      rw [simulateQ_bind, WriterT.run_bind]
      refine OnlyC.bind ?_ (fun result => OnlyC.map _ (ih result.1 (hnext result.1)))
      rw [simulateQ_spec_query]
      rcases input with (draw | bytes) | message
      · change OnlyC (liftM (liftM (CostSpec.query (.inl (.inl draw))) : OracleComp CostSpec _) :
          WriterT (QueryLog SigningSpec) (OracleComp CostSpec) _).run
        exact OnlyC.writerLift (OnlyC.query (fun h => h))
      · have hshort : IsShort bytes := by
          rcases h.1 with hnot | hzero
          · simpa [LongAdv] using hnot
          · omega
        change OnlyC (liftM (liftM (CostSpec.query (.inl (.inr (.inl bytes)))) : OracleComp CostSpec _) :
          WriterT (QueryLog SigningSpec) (OracleComp CostSpec) _).run
        exact OnlyC.writerLift (OnlyC.query (fun hlong => hlong hshort))
      · change OnlyC ((QueryImpl.withLogging (spec := SigningSpec) (m := OracleComp CostSpec)
          (fun message => GraphView.signCostSource parameter data message)) message).run
        rw [QueryImpl.run_withLogging_apply]
        exact OnlyC.bind (OnlyC.signCostSource _ _ _) (fun _ => OnlyC.pure' _)

omit [ShakeTable] in
theorem OnlyC.costGame (parameter : PublicParameter) (data : PublicData) (adversary : Adversary) :
    OnlyC (GraphView.costGame parameter data (internalize adversary)) := by
  unfold GraphView.costGame GraphView.costRest
  refine OnlyC.bind (OnlyC.tick _) (fun _ => ?_)
  refine OnlyC.bind ?_ (fun output => ?_)
  · exact OnlyC.costInteraction _ _ _ (OnlyAdv.map _ (OnlyAdv.internal _ _))
  · exact OnlyC.bind (OnlyC.liftHash (Short.Only.verify _ _ _)) (fun _ => OnlyC.pure' _)

end leanSphincs.Security.HiddenBridge

end

section

/-! For a computation that queries only short inputs, the stopped experiment over a uniform outside
table has the law of the one with a lazy outside oracle started from the structural cache. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenBridge

variable [Params]

open Completeness SeedModel Graph Assembly Reduce HiddenGraph Eager Internalize

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

theorem evalDist_stoppedExperiment_lazy {A α : Type}
    (model : HiddenRows.Model HashInput HashOutput A HiddenGraph.Coordinate)
    (cache : QueryCache HashSpec)
    (computation : OracleComp (HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate) α)
    (hshort : OnlyShort computation) (known : HiddenReveal.Knowledge HiddenGraph.Coordinate) :
    (($ᵗ Eager.Table) >>= fun outside =>
        HiddenRows.stoppedExperiment model (extend cache outside) computation known) =ᵈ (Option.map Prod.fst <$> HiddenOutside.stoppedExperiment model computation known cache) := by
  unfold HiddenRows.stoppedExperiment HiddenOutside.stoppedExperiment
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  rw [map_bind]
  exact EvalDistEq.bind_right _ fun table => evalDist_stopped_lazy model table computation hshort known cache

theorem probEvent_bind_congr₂ {α β γ : Type} (p : ProbComp α) (k₁ : α → ProbComp β)
    (k₂ : α → ProbComp γ) (event₁ : β → Prop) (event₂ : γ → Prop)
    (h : ∀ a, Pr{let x ← k₁ a}[event₁ x] = Pr{let x ← k₂ a}[event₂ x]) :
    Pr{let x ← p >>= k₁}[event₁ x] = Pr{let x ← p >>= k₂}[event₂ x] := by
  simp only [OracleComp.prEvent_bind_eq_tsum, h]

end leanSphincs.Security.HiddenBridge

end
