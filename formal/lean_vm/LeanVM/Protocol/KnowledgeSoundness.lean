/-
  LeanVM.Protocol.KnowledgeSoundness

  The straight-line knowledge extractor and its knowledge soundness, the end statement
  `LeanVM.KnowledgeSoundness` in its VCVio form (`KnowledgeSoundnessVcv`, `ExperimentVcv.lean`).
-/

module

public import LeanVM.Protocol.Extraction.AS.TopL
public import LeanVM.Protocol.ExperimentVcv
import LeanVM.Protocol.LeanVMRpmAS

/-!
# The knowledge extractor and its knowledge soundness

`transcriptExtractor`: the agreement-set extractor on the transcript's indices
(`Extraction.AS.extractML`, `Extraction/AS/TopL.lean`) on the adversary's transcript: it replays
the verifier's transcript operations over the transcript's forward answers the simulator took from
`F` (`RpmVcv.fwdF0`) up to the first permutation they do not answer and reads the rest of the proof
without the sponge, inverts every committed root's Merkle tree through the transcript's Keccak-256
evaluations, and descends from the final polynomial to level 0's stack, each fold round past the
stuck point lifted, each one before it decoding the previous round's word with at most one error on
the columns where the current tuple agrees with it; it runs the one stack it finds.
**`knowledgeSoundness_holds_vcv`**: it satisfies `KnowledgeSoundnessVcv`, with the end statement's
bound: whatever the agreement-set extractor over Newton's decoder returns, it returns
(`extractML_of_AS`), and that one is knowledge sound (`knowledgeSoundnessAS_holds`).
-/

namespace LeanVM

@[expose] public section

/-- **The knowledge extractor**, in the random-permutation model: the agreement-set extractor on
the adversary's transcript (`Extraction.AS.extractML`). -/
def transcriptExtractor : StraightLineExtractorVcv :=
  fun prog input T π ↦ Extraction.AS.extractML prog input (permutationQueriesVcv T) π

/-- An extractor that returns whatever a knowledge-sound extractor returns is knowledge sound. -/
theorem KnowledgeSoundnessVcv.of_imp {E₁ E₂ : StraightLineExtractorVcv}
    (h : ∀ prog input T proof t, E₁ prog input T proof = some t → E₂ prog input T proof = some t)
    (h₁ : KnowledgeSoundnessVcv E₁) : KnowledgeSoundnessVcv E₂ := fun A Q hQ ↦
  (prEvent_mono _ _ _ fun _ ho ↦ ⟨ho.1, fun ⟨t, ht, hv⟩ ↦ ho.2 ⟨t, h _ _ _ _ _ ht, hv⟩⟩).trans
    (h₁ A Q hQ)

/-- **Knowledge soundness holds** (in the random-permutation model), for `transcriptExtractor`. -/
theorem knowledgeSoundness_holds_vcv : KnowledgeSoundnessVcv transcriptExtractor :=
  KnowledgeSoundnessVcv.of_imp (fun _ _ _ _ _ h ↦ Extraction.AS.extractML_of_AS h)
    (knowledgeSoundnessAS_holds Protocol.Whir.Sound.newtonNearDecoder)

end

end LeanVM
