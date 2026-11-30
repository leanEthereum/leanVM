/-
  Zkvm.EndToEnd.KnowledgeSoundness

  The straight-line knowledge extractor and its knowledge soundness, the end statement
  `LeanVM.KnowledgeSoundness` of `Zkvm/Statement/LeanVm.lean`.
-/

module

public import Zkvm.Extraction.AgreementSet.Lite
import Zkvm.EndToEnd.LeanVMRpmASC
import Zkvm.EndToEnd.Instance
import Snark.Compiler.FiatShamir.Sound
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# The knowledge extractor and its knowledge soundness

`transcriptExtractor`: the agreement-set extractor on the lite layout
(`Extraction.AgreementSet.transcriptExtractorL`, `Extraction/AgreementSet/Lite.lean`) on the adversary's transcript:
it replays the verifier's transcript operations over the transcript's first forward answers,
inverts every committed root's Merkle tree through the transcript's Keccak-256 evaluations, and
descends from the final polynomial to level 0's stack, each fold round decoding the previous
round's word with at most one error on the columns where the current tuple agrees with it; it
runs the one stack it finds. **`knowledgeSoundness_holds`**: it satisfies `KnowledgeSoundness`,
with the end statement's bound: whatever it returns, the agreement-set extractor over Newton's
decoder returns (`extractL_eq`, `extractP_eq`, `extractC_eq`, `extractA_eq`, `extractM_of_ASF`,
`extractASF_of_extractASC`, `transcriptExtractorASC_eq`), which is knowledge sound: an instance of
the generic Fiat-Shamir theorem (`knowledgeSoundnessAS_of_generic`,
`Compiler.genericKnowledgeSound_holds`).
-/

namespace LeanVM

@[expose] public section

/-- **The knowledge extractor**, in the random-permutation model: the agreement-set extractor on
the adversary's transcript (`Extraction.AgreementSet.transcriptExtractorL`). -/
def transcriptExtractor : StraightLineExtractor := Extraction.AgreementSet.transcriptExtractorL

/-- An extractor that returns whatever a knowledge-sound extractor returns is knowledge sound. -/
theorem KnowledgeSoundness.of_imp {E₁ E₂ : StraightLineExtractor}
    (h : ∀ prog input T proof t, E₁ prog input T proof = some t → E₂ prog input T proof = some t)
    (h₁ : KnowledgeSoundness E₁) : KnowledgeSoundness E₂ := fun A Q hQ ↦
  (prEvent_mono _ _ _ fun _ ho ↦ ⟨ho.1, fun ⟨t, ht, hv⟩ ↦ ho.2 ⟨t, h _ _ _ _ _ ht, hv⟩⟩).trans
    (h₁ A Q hQ)

/-- **Knowledge soundness holds** (in the random-permutation model), for `transcriptExtractor`. -/
theorem knowledgeSoundness_holds : KnowledgeSoundness transcriptExtractor :=
  KnowledgeSoundness.of_imp (fun prog input T π t h ↦ by
    have h1 : transcriptExtractorASC Protocol.Whir.Sound.newtonValsDecoder prog input T π = some t := by
      rw [transcriptExtractorASC_eq]; exact h
    have h2 := Protocol.EndToEnd.Sound.extractASF_of_extractASC Protocol.Whir.Sound.newtonValsDecoder h1
    have h3 := Extraction.AgreementSet.extractM_of_ASF Protocol.Whir.Sound.newtonValsDecoder (T := T) h2
    show Extraction.AgreementSet.extractL prog input (permutationQueries T) π = some t
    rw [Extraction.AgreementSet.extractL_eq, Extraction.AgreementSet.extractP_eq, Extraction.AgreementSet.extractC_eq,
      Extraction.AgreementSet.extractA_eq]
    exact h3)
    (knowledgeSoundnessAS_of_generic Protocol.Compiler.genericKnowledgeSound_holds
      Protocol.Whir.Sound.newtonNearDecoder)

end

end LeanVM
