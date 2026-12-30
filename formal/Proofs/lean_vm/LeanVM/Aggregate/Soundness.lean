module

public import LeanVM.Aggregate.SoundnessVcv
import LeanVM.Aggregate.Verifier
public import LeanVM.Protocol.ExperimentRpm
import Common.QueryCost
import LeanVM.Protocol.EndToEnd.Complete.Fixed
import LeanVM.Guest.Start

/-!
# The aggregate verifier's acceptance, explained

`AggregateKnowledgeSoundness` (`Security/AggregateSoundness.lean`) is equivalent to its VCVio form
(`aggregateKnowledgeSoundness_iff_vcv`) and follows from `KnowledgeSoundness`,
`GuestKnowledgeSoundness` and `StatementDigestBinds` (`aggregateKnowledgeSoundness_of`): the
adversary's claims and proof, read as leanVM's statement and proof, make the same queries, and an
accepted proof the extractor does not explain is a break of leanVM's knowledge soundness.
-/

public section

open OracleComp OracleSpec

namespace LeanVM.Aggregate

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node
open Common (RandomPermutationOracles OracleQueryLog queryPermutation runWithRandomPermutation)

/-! ## The experiment in VCVio -/

/-- **The statement's experiment, read in VCVio and run, is VCVio's**, its transcript read as the
statement's. -/
theorem aggregateKnowledgeSoundnessExperiment_eq (A : Rpm.Comp (AggregateClaims × AggregateProof)) :
    runWithRandomPermutation (Rpm.toOracleComp (aggregateKnowledgeSoundnessExperiment A)) =
      (fun (claims, proof, transcript, accepted) ↦
          (claims, proof, transcriptOfVcv transcript, accepted)) <$>
        aggregateKnowledgeSoundnessExperimentVcv (Rpm.toOracleComp A) := by
  rw [aggregateKnowledgeSoundnessExperimentVcv, ← Common.runWithRandomPermutation_map]
  refine congrArg runWithRandomPermutation ?_
  rw [aggregateKnowledgeSoundnessExperiment, Rpm.toOracleComp_bind,
    toOracleComp_run_interp_recordQuery A [] [] rfl, bind_map_left, map_bind]
  refine bind_congr fun p ↦ ?_
  obtain ⟨⟨⟨claims, proof⟩, T⟩⟩ := p
  simp only [Rpm.toOracleComp_bind, AggregateProof.toOracleComp_verifyWith, Rpm.toOracleComp_pure, map_bind,
    map_pure]

/-- **`AggregateKnowledgeSoundness` is its VCVio form**, for an extractor read on VCVio's log as the
statement's transcript. -/
theorem aggregateKnowledgeSoundness_iff_vcv_extractor (D : CostMachine.Program)
    (extractor : StraightLineExtractor) :
    AggregateKnowledgeSoundness D extractor ↔
      AggregateKnowledgeSoundnessVcv D fun prog input T proof ↦
        extractor prog input (transcriptOfVcv T) proof := by
  rw [AggregateKnowledgeSoundnessVcv, ← Rpm.forall_toOracleComp]
  refine forall_congr' fun A ↦ forall_congr' fun Q ↦ ?_
  rw [Rpm.queryCostAtMost_permutationCallCost_iff,
    Rpm.Pr_run_le_iff _ _ (knowledgeSoundnessBound_nonneg Q),
    aggregateKnowledgeSoundnessExperiment_eq, prEvent_map, ← knowledgeSoundnessBound_eq]

/-- **`AggregateKnowledgeSoundness` of the extractor a program computes is its VCVio form.** -/
theorem aggregateKnowledgeSoundness_iff_vcv (D P : CostMachine.Program) :
    AggregateKnowledgeSoundness D (extractorComputedBy P) ↔
      AggregateKnowledgeSoundnessVcv D (extractorComputedByVcv P) := by
  rw [aggregateKnowledgeSoundness_iff_vcv_extractor, extractorComputedBy_comp_transcriptOfVcv]

/-! ## Knowledge soundness -/

/-- An accepted proof the extractor does not explain, read as leanVM's statement and proof, is a
break of leanVM's knowledge soundness: the extracted execution decodes, by
`GuestKnowledgeSoundness`, to a statement of the accepted digest, which `StatementDigestBinds`
identifies with the accepted statement or turns into a collision. -/
private theorem breaks_of {D : CostMachine.Program} {extractor : StraightLineExtractorVcv}
    (hG : GuestKnowledgeSoundness D) (hB : StatementDigestBinds) (claims : AggregateClaims)
    (proof : AggregateProof) (T : OracleQueryLog) (b : Bool) (hb : b = true)
    (hno : ¬ ∃ (execution : Execution Guest.guestProgram) (decoding : Decoding),
      extractor Guest.guestProgram
          (.ofDigest (statementDigest (deployedIv Guest.guestProgram) (statement claims proof)))
          T proof.proof = some execution ∧
        CostMachine.output D (guestWitnessDecoderBudget execution)
            (CostMachine.encodeGuestWitnessDecoderInput Guest.guestProgram execution) =
          some (CostMachine.encode decoding) ∧
        ExplainsStatement (statement claims proof) decoding) :
    BreaksKnowledgeSoundnessVcv extractor
      ⟨Guest.guestProgram,
        .ofDigest (statementDigest (deployedIv Guest.guestProgram) (statement claims proof)),
        proof.proof, b, T⟩ := by
  refine ⟨hb, ?_⟩
  rintro ⟨t, hx, hv⟩
  obtain ⟨d, hdec, hd, hrel⟩ := hG _ t hv
  refine hno ⟨t, d, hx, hdec, ?_⟩
  rcases hB _ _ _ _ (hd.trans (Guest.End.publicDigest_publicInputOf _)) with ⟨h1, h2⟩ | hc
  · exact Or.inl ⟨h1, h2, h1 ▸ h2 ▸ hrel⟩
  · exact Or.inr hc

/-- **`AggregateKnowledgeSoundnessVcv` follows from three end theorems**: the adversary's output
read as leanVM's statement and proof makes the same queries, and the aggregate verifier's acceptance
of sorted claims is leanVM's verifier's. -/
theorem aggregateKnowledgeSoundnessVcv_of {D : CostMachine.Program}
    {extractor : StraightLineExtractorVcv} (hK : KnowledgeSoundnessVcv extractor)
    (hG : GuestKnowledgeSoundness D) (hB : StatementDigestBinds) :
    AggregateKnowledgeSoundnessVcv D extractor := by
  intro A Q hA
  refine le_trans ?_ (hK ((fun cp : AggregateClaims × AggregateProof ↦
    ((Guest.guestProgram, PublicInput.ofDigest
      (statementDigest (deployedIv Guest.guestProgram) (statement cp.1 cp.2))), cp.2.proof)) <$> A)
    Q (Common.isWeightBound_map _ hA))
  unfold aggregateKnowledgeSoundnessExperimentVcv knowledgeSoundnessExperimentVcv
  rw [simulateQ_map, StateT.run_map, bind_map_left, LeanVM.runWithRandomPermutation_bind,
    LeanVM.runWithRandomPermutation_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun ⟨⟨⟨claims, proof⟩, T⟩, s⟩ ↦ ?_
  dsimp only
  have hv := AggregateProof.verifyWith_eq (m := OracleComp RandomPermutationOracles) queryPermutation proof claims
  by_cases hs : claims.Sorted = true
  · simp only [hs, ↓reduceIte] at hv
    rw [hv, bind_map_left]
    simp only [bind_pure_comp, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]
    refine prEvent_mono _ _ _ fun z ⟨hz, hno⟩ ↦ ?_
    simp only [Bool.and_eq_true] at hz
    exact breaks_of hG hB claims proof T z.1 hz.1.1 hno
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hv
    rw [hv, pure_bind]
    refine le_trans (le_of_eq ?_) zero_le
    simp

/-- **`AggregateKnowledgeSoundness` follows from three end theorems**: an accepted proof whose
extracted execution decodes, by `GuestKnowledgeSoundness`, to a statement of the accepted digest,
which `StatementDigestBinds` identifies with the accepted statement or turns into a collision: the
event is within `KnowledgeSoundness`'s, for the adversary read as leanVM's. -/
theorem aggregateKnowledgeSoundness_of {D : CostMachine.Program}
    {extractor : StraightLineExtractor} (hK : KnowledgeSoundness extractor)
    (hG : GuestKnowledgeSoundness D) (hB : StatementDigestBinds) :
    AggregateKnowledgeSoundness D extractor :=
  (aggregateKnowledgeSoundness_iff_vcv_extractor D extractor).2
    (aggregateKnowledgeSoundnessVcv_of ((knowledgeSoundness_iff_vcv extractor).1 hK) hG hB)

end LeanVM.Aggregate

end
