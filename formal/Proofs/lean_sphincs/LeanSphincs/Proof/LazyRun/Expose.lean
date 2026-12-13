module

public import LeanSphincs.Proof.Classification.Win
public import LeanSphincs.Proof.LazyRun.Debt

@[expose] public section

/-! Exposing coordinates at the start: the stopped experiment may start from any knowledge that
agrees with the coordinate table, such as the chain values at and above every prepared word. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenBridge

variable [Params]

open HiddenReveal HiddenCost Eager Short Concrete

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

section Generic

variable {ι : Type} [Fintype ι]
noncomputable local instance exposeDecEqCoordinate : DecidableEq ι := Classical.decEq _

/-- Exposing a list of coordinates of a table. -/
noncomputable def exposeT (table : ι → Digest) : List ι → Knowledge ι → Knowledge ι
  | [], known => known
  | c :: cs, known => exposeT table cs (known.cacheQuery c (table c))

/-- Sampling a list of coordinates. -/
noncomputable def exposeR : List ι → Knowledge ι → ProbComp (Knowledge ι)
  | [], known => pure known
  | c :: cs, known => (randomOracle (spec := ι →ₒ Digest) c).run known >>= fun r => exposeR cs r.2

omit [Fintype ι] in
theorem knownAgrees_exposeT (table : ι → Digest) :
    ∀ (cs : List ι) (known : Knowledge ι), HiddenRows.KnownAgrees table known →
      HiddenRows.KnownAgrees table (exposeT table cs known)
  | [], _, h => h
  | c :: cs, _, h => knownAgrees_exposeT table cs _ (h.reveal c)

theorem evalDist_completion_exposeT {β : Type} (next : (ι → Digest) → Knowledge ι → ProbComp β) :
    ∀ (cs : List ι) (known : Knowledge ι),
      (completion known >>= fun table => next table (exposeT table cs known)) =ᵈ (exposeR cs known >>= fun known' => completion known' >>= fun table => next table known')
  | [], _ => by simp only [exposeT, exposeR, pure_bind, EvalDistEq.refl]
  | c :: cs, known => by
      simp only [exposeT, exposeR, bind_assoc]
      refine (completion_reveal known c
        (fun value table => next table (exposeT table cs (known.cacheQuery c value)))).trans ?_
      refine OracleComp.EvalDistEq.bind_congr_of_support _ ?_
      rintro ⟨value, known'⟩ hr
      have hcache := HiddenDebt.randomOracle_known_support known c _ hr
      dsimp only at hcache ⊢
      rw [← hcache]
      exact evalDist_completion_exposeT next cs known'

omit [Fintype ι] in
/-- Exposing a list keeps what was known, and knows exactly what was known and the list. -/
theorem exposeR_known_all :
    ∀ (cs : List ι) (known k : HiddenReveal.Knowledge ι), k ∈ support (exposeR cs known) →
      (∀ c v, known c = some v → k c = some v) ∧ (∀ c, k c ≠ none ↔ known c ≠ none ∨ c ∈ cs)
  | [], known, k, hk => by
      rw [exposeR, support_pure, Set.mem_singleton_iff] at hk
      subst hk
      exact ⟨fun _ _ h => h, fun c => by simp⟩
  | c :: cs, known, k, hk => by
      rw [exposeR, mem_support_bind_iff] at hk
      obtain ⟨r, hr, hk⟩ := hk
      obtain ⟨h1, h2⟩ := exposeR_known_all cs r.2 k hk
      cases hc : known c with
      | none =>
          rw [QueryImpl.withCaching_run_none _ hc, support_map] at hr
          obtain ⟨value, _, rfl⟩ := hr
          have hne : ∀ c', c' ≠ c → (known.cacheQuery c value) c' = known c' :=
            fun c' h => QueryCache.cacheQuery_of_ne _ _ h
          refine ⟨fun c' v hv => h1 c' v ?_, fun c' => ?_⟩
          · have hcc : c' ≠ c := by
              rintro rfl
              rw [hv] at hc
              cases hc
            rw [hne c' hcc]
            exact hv
          · rw [h2 c', List.mem_cons]
            by_cases hcc : c' = c
            · subst hcc
              simp
            · rw [hne c' hcc]
              simp [hcc]
      | some value =>
          rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hr
          subst hr
          refine ⟨h1, fun c' => ?_⟩
          rw [h2 c', List.mem_cons]
          by_cases hcc : c' = c
          · subst hcc
            simp [hc]
          · simp [hcc]

end Generic

open Completeness SeedModel Graph Assembly Reduce HiddenGraph Internalize GraphView


attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

set_option maxRecDepth 100000 in
/-- The stopped experiment may start from the known coordinates and any list of exposed table coordinates. -/
theorem seedFree_le_expose (adversary : Adversary) (q : Nat)
    (event : Option Bool × List (HiddenCost.Entry HashInput) → Prop)
    (cs : HashOutput → HiddenGraph.Table → CoordinateHighs → RemainingOutputs → Eager.Table → List Coordinate) :
    Pr{let x ← seedFreeExperiment adversary q}[event x] ≤
      Pr{let x ← (do
        let keyOutput ← $ᵗ HashOutput
        let fixed ← $ᵗ HiddenGraph.Table
        let highs ← $ᵗ CoordinateHighs
        let remaining ← $ᵗ RemainingOutputs
        let outsideTable ← $ᵗ Eager.Table
        let known ← exposeR (cs keyOutput fixed highs remaining outsideTable)
          (knownOf fixed)
        HiddenRows.stoppedExperiment (sampleModel keyOutput highs remaining)
          (outsideFn (splitMaterial keyOutput highs remaining fixed)
            (splitAnswers highs remaining fixed) outsideTable)
          (HiddenCost.erase (HiddenCost.trace
            (sampleProgram adversary q keyOutput fixed highs remaining)))
          known)}[(HiddenReveal.StopOr event) x] := by
  rw [(evalDist_seedFree_completion adversary q).prEvent_eq]
  refine probEvent_bind_mono_support _ _ _ _ _ fun keyOutput _ => ?_
  refine probEvent_bind_mono_support _ _ _ _ _ fun fixed _ => ?_
  refine probEvent_bind_mono_support _ _ _ _ _ fun highs _ => ?_
  refine probEvent_bind_mono_support _ _ _ _ _ fun remaining _ => ?_
  refine probEvent_bind_mono_support _ _ _ _ _ fun outsideTable _ => ?_
  unfold HiddenRows.stoppedExperiment
  rw [(evalDist_completion_exposeT
    (fun table known => HiddenRows.stopped (sampleModel keyOutput highs remaining) table
      (outsideFn (splitMaterial keyOutput highs remaining fixed)
        (splitAnswers highs remaining fixed) outsideTable)
      (HiddenCost.erase (HiddenCost.trace (sampleProgram adversary q keyOutput fixed highs remaining)))
      known)
    (cs keyOutput fixed highs remaining outsideTable) (knownOf fixed)).symm.prEvent_eq]
  refine probEvent_bind_mono_support _ _ _ _ _ fun table htable => ?_
  rw [hiddenRun_eq]
  exact costRun_le_stopped (sampleModel keyOutput highs remaining) table
    (outsideFn (splitMaterial keyOutput highs remaining fixed) (splitAnswers highs remaining fixed) outsideTable)
    (sampleProgram adversary q keyOutput fixed highs remaining) _
    (knownAgrees_exposeT table _ _ (HiddenRows.knownAgrees_of_mem_completion htable)) event

/-- The preparation's search results read off an answer function. -/
noncomputable def resultsOf (parameter : PublicParameter) (message : OtsKey → HashInput)
    (f : QueryImpl HashSpec Id) : OtsKey → Option (Counter × Encoding) :=
  fun key => Prefix.firstEncoding f parameter key.1 key.2.1 key.2.2 (message key) encodingAttemptLimit 0

theorem extend_agrees (cache : QueryCache HashSpec) (table : Eager.Table) :
    cache.AgreesWithFn (extend cache table) := fun input answer h => by
  simp [extend, h]

theorem evalDist_expose_prep {A α : Type}
    (model : HiddenRows.Model HashInput HashOutput A HiddenGraph.Coordinate)
    (base : QueryCache HashSpec) (parameter : PublicParameter) (message : OtsKey → HashInput)
    (hmessage : ∀ key, Short.ShortMessage (message key))
    (computation : OracleComp (HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate) α)
    (hshort : OnlyShort computation) (known : HiddenReveal.Knowledge HiddenGraph.Coordinate)
    (cs : (OtsKey → Option (Counter × Encoding)) → List Coordinate) :
    (($ᵗ Eager.Table) >>= fun outside =>
        exposeR (cs (resultsOf parameter message (extend base outside))) known >>= fun known' =>
          HiddenRows.stoppedExperiment model (extend base outside) computation known') =ᵈ ((simulateQ randomOracle (searchAll parameter message)).run base >>= fun prepared =>
        exposeR (cs prepared.1) known >>= fun known' =>
          Option.map Prod.fst <$> HiddenOutside.stoppedExperiment model computation known' prepared.2) := by
  refine (evalDist_eager_prefix (searchAll parameter message) (Only.searchAll parameter message hmessage) base
    (fun f => exposeR (cs (resultsOf parameter message f)) known >>= fun known' =>
      HiddenRows.stoppedExperiment model f computation known')).trans ?_
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun prepared hprepared => ?_
  have hres : ∀ outside, resultsOf parameter message (extend prepared.2 outside) = prepared.1 := by
    intro outside
    funext key
    exact (preparation_support parameter message base prepared hprepared (extend prepared.2 outside)
      (extend_agrees _ _)).2 key
  simp only [hres]
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  exact EvalDistEq.bind_right _ fun known' =>
    evalDist_stoppedExperiment_lazy model _ computation hshort known'

/-- The prepared word of a key (the dummy word when the search failed). -/
noncomputable def preparedWord (results : OtsKey → Option (Counter × Encoding)) (key : OtsKey) : Encoding :=
  ((results key).map Prod.snd).getD ReferenceChoice.dummyWord

/-- Chain coordinates of a retained key at and above its prepared word. -/
def AboveWord (results : OtsKey → Option (Counter × Encoding)) :
    Coordinate → Prop
  | .chain lay tree leaf chain position =>
      PrunedGraph.KeyActive lay tree leaf ∧ (preparedWord results (lay, tree, leaf) chain).val ≤ position.val
  | _ => False

noncomputable def aboveList (results : OtsKey → Option (Counter × Encoding)) :
    List Coordinate :=
  (Finset.univ.filter (AboveWord results)).toList

theorem mem_aboveList {results : OtsKey → Option (Counter × Encoding)}
    {c : Coordinate} : c ∈ aboveList results ↔ AboveWord results c := by
  simp [aboveList]

end leanSphincs.Security.HiddenBridge
