module

public import Zkvm.Statement.Corollaries
public import Zkvm.EndToEnd.BatchSoundness

public section

/-- **The corollaries follow from leanVM's end theorems**: batch knowledge soundness from
`leanVmKnowledgeSoundness` alone (`LeanVM.batchKnowledgeSoundness_of_knowledgeSoundness`,
`LeanVM.batchKnowledgeSoundness_pairs`). -/
theorem Zkvm.corollaries_of_theorems {extractorProgram : Cost.Machine.Program}
    (h : Zkvm.Statement.Theorems (leanVmKnowledgeExtractor := extractorProgram)) :
    Zkvm.Statement.Corollaries (leanVmKnowledgeExtractor := extractorProgram) where
  leanVmBatchKnowledgeSoundness :=
    ⟨LeanVM.batchKnowledgeSoundness_of_knowledgeSoundness h.leanVmKnowledgeSoundness,
      fun adversary _ _ hA hk ↦ LeanVM.batchKnowledgeSoundness_pairs h.leanVmKnowledgeSoundness
        adversary hA hk⟩

end
