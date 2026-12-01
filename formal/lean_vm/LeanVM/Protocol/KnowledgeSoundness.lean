/-
  LeanVM.Protocol.KnowledgeSoundness

  The straight-line knowledge extractor and its knowledge soundness, the end statement
  `LeanVM.KnowledgeSoundness` of `Statement/LeanVm.lean`.
-/

module

public import LeanVM.Protocol.LeanVMRpmASC
public import LeanVM.Protocol.Extraction.AS.Lite
public import LeanVM.Protocol.Whir.Sound.DescentT

/-!
# The knowledge extractor and its knowledge soundness

`transcriptExtractor`: the agreement-set extractor on the lite layout
(`Extraction.AS.transcriptExtractorL`) on the adversary's transcript: it replays the verifier's
transcript operations over the transcript's first forward answers and inverts every committed root's
Merkle tree through the preimages the store of the transcript's sponge graph resolves (EthLib's
`transcriptGraphOn256` and `preimage256`).
**`knowledgeSoundness_holds`**: it satisfies `KnowledgeSoundness`, with the end statement's bound:
it returns whatever the computable agreement-set extractor over Newton's decoder returns
(`transcriptExtractor_of_ASC`), which is the agreement-set extractor over that decoder
(`transcriptExtractorASC_eq`), knowledge sound (`knowledgeSoundnessAS_holds`).
-/

namespace LeanVM

open LeanVM.Semantics LeanVM.Protocol

@[expose] public section

/-- **The knowledge extractor**, in the random-permutation model: the agreement-set extractor on
the lite layout (`Extraction.AS.transcriptExtractorL`) on the store of the adversary's transcript's
sponge graph. -/
def transcriptExtractor : StraightLineExtractor := Extraction.AS.transcriptExtractorL

/-- Wherever the computable agreement-set extractor over Newton's decoder returns an execution, the
knowledge extractor returns it. -/
theorem transcriptExtractor_of_ASC {prog : Semantics.LeanIsaProgram} {input : PublicInput}
    {T : Common.OracleQueryLog} {proof : Compile.Proof} {t : Execution prog}
    (h : transcriptExtractorASC Protocol.Whir.Sound.newtonValsDecoder prog input T proof = some t) :
    transcriptExtractor prog input T proof = some t := by
  have h1 := Protocol.EndToEnd.Sound.extractASF_of_extractASC _ h
  rw [← Extraction.AS.extractM_eq_ASF] at h1
  change Extraction.AS.extractL _ _ _ _ = _
  rw [Extraction.AS.extractL_eq, Extraction.AS.extractP_eq, Extraction.AS.extractC_eq,
    Extraction.AS.extractA_eq]
  exact h1

/-- An extractor that returns whatever a knowledge-sound extractor returns is knowledge sound. -/
theorem KnowledgeSoundness.of_imp {E₁ E₂ : StraightLineExtractor}
    (h : ∀ prog input T proof t, E₁ prog input T proof = some t → E₂ prog input T proof = some t)
    (h₁ : KnowledgeSoundness E₁) : KnowledgeSoundness E₂ := fun A Q hQ ↦
  (prEvent_mono _ _ _ fun _ ho ↦ ⟨ho.1, fun ⟨t, ht, hv⟩ ↦ ho.2 ⟨t, h _ _ _ _ _ ht, hv⟩⟩).trans
    (h₁ A Q hQ)

/-- **Knowledge soundness holds** (in the random-permutation model), for `transcriptExtractor`. -/
theorem knowledgeSoundness_holds : KnowledgeSoundness transcriptExtractor := by
  refine KnowledgeSoundness.of_imp (fun _ _ _ _ _ h ↦ transcriptExtractor_of_ASC h) ?_
  rw [transcriptExtractorASC_eq]
  exact knowledgeSoundnessAS_holds Protocol.Whir.Sound.newtonNearDecoder

end

end LeanVM
