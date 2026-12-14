module

public import LeanSphincs.Proof.LazyRun.RichProgram
public import LeanSphincs.Proof.LazyRun.ShortQueries

@[expose] public section

/-! Every canonical WOTS+C encoding search of the key is answered from an independent pre-sampled
table placed in the initial cache of the lazy outside oracle: the targets are fixed before the run. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenBridge

variable [Params] [ShakeTable]

open Eager Short HiddenCost Concrete

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

/-- Every key's canonical WOTS encoding search of its message, run in order. -/
def searchAll (parameter : PublicParameter) (message : OtsKey → HashInput) :
    OracleComp HashSpec (OtsKey → Option (Counter × Encoding)) := do
  let found ← Concrete.sequenceFin fun lay : Layer => Concrete.sequenceFin fun tree : TreeIndex =>
    Concrete.sequenceFin fun leaf : LeafIndex =>
      ReferenceChoice.search parameter lay tree leaf (message (lay, tree, leaf)) encodingAttemptLimit 0
  return fun key => found key.1 key.2.1 key.2.2

omit [ShakeTable] in
theorem Only.searchAll (parameter : PublicParameter) (message : OtsKey → HashInput)
    (hmsg : ∀ key, Short.ShortMessage (message key)) :
    Short.Only (searchAll parameter message) :=
  Short.Only.bind (Short.Only.sequenceFin _ fun _ => Short.Only.sequenceFin _ fun _ =>
    Short.Only.sequenceFin _ fun _ => Only.search _ _ _ _ _ (hmsg _) _ _) (fun _ => Short.Only.pure' _)

def keyMessages (data : GraphView.PublicData) : OtsKey → HashInput := fun key =>
  data.keyMessage key.1 key.2.1 key.2.2

omit [ShakeTable] in
/-- A short hash computation on the lazy oracle, then sampling the remaining table, is the eager table. -/
theorem evalDist_eager_prefix {β γ : Type} (computation : OracleComp HashSpec γ)
    (hshort : Short.Only computation) (cache : QueryCache HashSpec)
    (next : (HashInput → HashOutput) → ProbComp β) :
    (($ᵗ Eager.Table) >>= fun outside => next (extend cache outside)) =ᵈ ((simulateQ randomOracle computation).run cache >>= fun result =>
        ($ᵗ Eager.Table) >>= fun outside => next (extend result.2 outside)) := by
  induction computation using OracleComp.inductionOn generalizing cache with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, pure_bind, EvalDistEq.refl]
  | query_bind input next' ih =>
      rw [Short.Only, isQueryBoundP_query_bind_iff] at hshort
      have hnext : ∀ answer, Short.Only (next' answer) := fun answer => by
        have := hshort.2 answer
        split at this <;> simpa [Short.Only] using this
      have hinput : IsShort input := by
        rcases hshort.1 with hnot | hzero
        · exact Classical.not_not.mp hnot
        · omega
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
      change _ =ᵈ (randomOracle (spec := HashSpec) input).run cache >>= _
      cases hc : cache input with
      | some answer =>
          rw [QueryImpl.withCaching_run_some _ hc, pure_bind]
          exact ih answer (hnext answer) cache
      | none =>
          rw [QueryImpl.withCaching_run_none _ hc, bind_map_left]
          have hupdate : ∀ (answer : HashOutput) (outside : Eager.Table),
              next (extend (cache.cacheQuery input answer) outside) =
                (fun table => next (extend cache table)) (Function.update outside ⟨input, hinput⟩ answer) := by
            intro answer outside
            simp only [extend_cacheQuery cache outside hinput hc answer]
          have hassoc : (($ᵗ HashOutput : ProbComp HashOutput) >>= fun answer => ($ᵗ Eager.Table) >>=
                fun outside => pure (Function.update outside ⟨input, hinput⟩ answer)) >>=
                  (fun outside => next (extend cache outside)) =
              ($ᵗ HashOutput : ProbComp HashOutput) >>= fun answer => ($ᵗ Eager.Table) >>= fun outside =>
                next (extend (cache.cacheQuery input answer) outside) := by
            simp only [bind_assoc, pure_bind, hupdate]
          refine ((uniformSample_bind_update_evalDistEq (D := ShortIn) (R := HashOutput)
            ⟨input, hinput⟩).bind_left _).symm.trans ?_
          rw [hassoc]
          change _ =ᵈ uniformSampleImpl (spec := HashSpec) input >>= _
          exact EvalDistEq.bind_right _ fun answer => ih answer (hnext answer) _

section Game

open Completeness SeedModel Graph Assembly Reduce HiddenGraph Internalize GraphView


attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

/-- The preparation of one sample: every canonical encoding search, from the structural cache. -/
noncomputable def preparation (keyOutput : HashOutput) (fixed : HiddenGraph.Table)
    (highs : CoordinateHighs) (remaining : RemainingOutputs) :
    ProbComp ((OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec) :=
  (simulateQ randomOracle (searchAll (truncateHash keyOutput)
    (keyMessages (sampleData keyOutput fixed highs remaining)))).run
    (structCache (splitMaterial keyOutput highs remaining fixed) (splitAnswers highs remaining fixed))

end Game

end leanSphincs.Security.HiddenBridge
