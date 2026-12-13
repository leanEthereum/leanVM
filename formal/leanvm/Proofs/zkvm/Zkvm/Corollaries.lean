module

public import Theory.Zkvm.Corollaries
public import Zkvm.EndToEnd.BatchSoundness
import Zkvm.ExperimentRpm

public section

/-- **The corollaries follow from leanVM's end theorems**: batch knowledge soundness from
`leanVmKnowledgeSoundness` alone, read in VCVio (`LeanVM.knowledgeSoundness_iff_vcv`,
`LeanVM.batchKnowledgeSoundness_of_knowledgeSoundness`, `LeanVM.batchKnowledgeSoundness_pairs`),
the bound in `ℝ≥0∞` the statement's read there (`LeanVM.knowledgeSoundnessBound_eq`). -/
theorem Zkvm.corollaries_of_theorems {extractorProgram : Cost.Machine.Program}
    (h : Zkvm.Statement.Theorems (leanVmKnowledgeExtractor := extractorProgram)) :
    Zkvm.Statement.Corollaries (leanVmKnowledgeExtractor := extractorProgram) :=
  have hks := (LeanVM.knowledgeSoundness_iff_vcv _).1 h.leanVmKnowledgeSoundness
  have hb : (fun Q ↦ ENNReal.ofReal (LeanVM.knowledgeSoundnessBound Q : ℝ)) =
      LeanVM.knowledgeSoundnessBoundVcv :=
    funext fun Q ↦ (LeanVM.knowledgeSoundnessBound_eq Q).symm
  { leanVmBatchKnowledgeSoundness :=
      ⟨by rw [hb]; exact LeanVM.batchKnowledgeSoundness_of_knowledgeSoundness hks,
        fun adversary _ _ hA hk ↦ by
          rw [← LeanVM.knowledgeSoundnessBound_eq]
          exact LeanVM.batchKnowledgeSoundness_pairs hks adversary hA hk⟩ }

end
