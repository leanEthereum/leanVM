/-
  LeanVM.Protocol.KnowledgeSoundness

  The straight-line knowledge extractor and its knowledge soundness, the end statement
  `LeanVM.KnowledgeSoundness` of `Statement/LeanVm.lean`.
-/

module

public import LeanVM.Protocol.LeanVMRpmASC
public import LeanVM.Protocol.Whir.Sound.DescentT

/-!
# The knowledge extractor and its knowledge soundness

`transcriptExtractor`: the computable agreement-set extractor over Newton's decoder
(`transcriptExtractorASC`) on the adversary's transcript: it replays the verifier's transcript
operations over the transcript's first forward answers and inverts every committed root's Merkle
tree through the transcript's Keccak-256 evaluations (EthLib's `transcriptPaths256`).
**`knowledgeSoundness_holds`**: it satisfies `KnowledgeSoundness`, with the end statement's bound:
it is the agreement-set extractor over Newton's decoder (`transcriptExtractorASC_eq`), which is
knowledge sound (`knowledgeSoundnessAS_holds`).
-/

namespace LeanVM

@[expose] public section

/-- **The knowledge extractor**, in the random-permutation model: the computable agreement-set
extractor over Newton's decoder on the adversary's transcript (`transcriptExtractorASC`). -/
noncomputable def transcriptExtractor : StraightLineExtractor :=
  transcriptExtractorASC Protocol.Whir.Sound.newtonValsDecoder

/-- An extractor that returns whatever a knowledge-sound extractor returns is knowledge sound. -/
theorem KnowledgeSoundness.of_imp {E₁ E₂ : StraightLineExtractor}
    (h : ∀ prog input T proof t, E₁ prog input T proof = some t → E₂ prog input T proof = some t)
    (h₁ : KnowledgeSoundness E₁) : KnowledgeSoundness E₂ := fun A Q hQ ↦
  (prEvent_mono _ _ _ fun _ ho ↦ ⟨ho.1, fun ⟨t, ht, hv⟩ ↦ ho.2 ⟨t, h _ _ _ _ _ ht, hv⟩⟩).trans
    (h₁ A Q hQ)

/-- **Knowledge soundness holds** (in the random-permutation model), for `transcriptExtractor`. -/
theorem knowledgeSoundness_holds : KnowledgeSoundness transcriptExtractor := by
  unfold transcriptExtractor
  rw [transcriptExtractorASC_eq]
  exact knowledgeSoundnessAS_holds Protocol.Whir.Sound.newtonNearDecoder

end

end LeanVM
