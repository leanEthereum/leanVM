module

public import Snark.ExperimentRpm
public import Common.Probability
public import Zkvm.Cost.ExtractorVcv

/-!
# The statement's experiments are VCVio's

`Security/LeanVm.lean` states knowledge soundness and completeness over the statement's model
(`Rpm.Comp`, run by `Rpm.run`, probabilities in `Rat`); `Zkvm/ExperimentVcv.lean` states them in
VCVio, where the proofs are. The generic bridge of leanVM's argument (`Snark/ExperimentRpm.lean`:
`Snark.Argument.knowledgeSound_iff_vcv`, `Snark.Argument.completenessExperiment_le_iff_vcv`, the
log read entry by entry as the statement's, `Snark.logOfVcv`) reads them so at
leanVM's relation, the bounds in `Rat` VCVio's in `ℝ≥0∞` (`Rpm.ofReal_bound_five`), and the
extractor a program computes reads the same numbers from either transcript
(`extractorComputedBy_logOfVcv`).

`knowledgeSoundness_extractorComputedBy_iff_vcv` and `completeness_iff_vcv` conclude.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics Iop Snark Common Common.Parameters
open Common (RandomPermutationOracles OracleQueryLog PermutationQuery)

/-! ## The verifier over the statement's `π` -/

/-- **leanVM's verifier over the statement's `π`, read in VCVio, is the verifier over VCVio's**
(`Snark.Argument.toOracleComp_verifier` at leanVM's argument). -/
theorem toOracleComp_leanVmVerifier (prog : LeanIsaProgram) (input : PublicInput) (proof : Proof) :
    Rpm.toOracleComp (leanVmVerifier Rpm.queryPermutation prog input proof) =
      leanVmVerifier Common.queryPermutation prog input proof :=
  leanVmArgument.toOracleComp_verifier (prog, input) proof

/-! ## Knowledge soundness -/

theorem knowledgeSoundnessBound_eq (Q : ℕ) :
    knowledgeSoundnessBoundVcv Q = ENNReal.ofReal (knowledgeSoundnessBound Q : ℝ) :=
  (Rpm.ofReal_bound_five Q 14 14 125 256).symm

theorem knowledgeSoundnessBound_nonneg (Q : ℕ) : 0 ≤ knowledgeSoundnessBound Q := by
  unfold knowledgeSoundnessBound
  positivity

/-- **The statement's knowledge soundness is VCVio's**, for an extractor read on VCVio's log as the
statement's transcript. -/
theorem knowledgeSoundness_iff_vcv (extractor : StraightLineExtractor) :
    KnowledgeSoundness extractor ↔
      KnowledgeSoundnessVcv (Snark.StraightLineExtractor.toVcv extractor) := by
  have hb : (fun Q ↦ ENNReal.ofReal (knowledgeSoundnessBound Q : ℝ)) = knowledgeSoundnessBoundVcv :=
    funext fun Q ↦ (knowledgeSoundnessBound_eq Q).symm
  unfold KnowledgeSoundness KnowledgeSoundnessVcv
  rw [← hb]
  exact Snark.Argument.knowledgeSound_iff_vcv leanVmArgument _ extractor
    knowledgeSoundnessBound_nonneg

/-! ## The extractor a program computes -/

/-- **The extractor's input from the statement's transcript is the one from VCVio's log.** -/
theorem encodeLeanVmKnowledgeExtractorInput_logOfVcv (prog : LeanIsaProgram)
    (input : PublicInput) (T : OracleQueryLog) (proof : Proof) :
    CostMachine.encodeLeanVmKnowledgeExtractorInput prog input (Snark.logOfVcv T) proof =
      CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T proof := by
  have he : ∀ e : PermutationQuery KeccakState × KeccakState,
      Cost.Machine.encode (Snark.queryOfVcv e.1, e.2) = Cost.Machine.encode e := by
    rintro ⟨x | y, z⟩ <;> rfl
  have hq : Cost.Machine.encode (Snark.permutationQueries (Snark.logOfVcv T)) =
      Cost.Machine.encode (Snark.permutationQueriesVcv T) := by
    rw [Snark.permutationQueries_logOfVcv]
    show List.length _ :: _ = List.length _ :: _
    rw [List.length_map, List.flatMap_map]
    exact congrArg _ (List.flatMap_congr fun e _ ↦ he e)
  simp only [CostMachine.encodeLeanVmKnowledgeExtractorInput,
    CostMachine.encodeLeanVmKnowledgeExtractorInputVcv, hq]

/-- **The extractor a program computes reads the same from the statement's transcript as from
VCVio's log.** -/
theorem extractorComputedBy_logOfVcv (P : Cost.Machine.Program) (x : ProgramAndInput)
    (T : OracleQueryLog) (proof : Proof) :
    extractorComputedBy P x (Snark.logOfVcv T) proof = extractorComputedByVcv P x T proof := by
  simp only [extractorComputedBy, extractorComputedByVcv,
    encodeLeanVmKnowledgeExtractorInput_logOfVcv, Snark.permutationQueries_logOfVcv,
    List.length_map]

theorem extractorComputedBy_toVcv (P : Cost.Machine.Program) :
    Snark.StraightLineExtractor.toVcv (extractorComputedBy P) = extractorComputedByVcv P := by
  funext x T proof
  exact extractorComputedBy_logOfVcv P x T proof

/-- **The statement's knowledge soundness of the extractor a program computes is VCVio's.** -/
theorem knowledgeSoundness_extractorComputedBy_iff_vcv (P : Cost.Machine.Program) :
    KnowledgeSoundness (extractorComputedBy P) ↔
      KnowledgeSoundnessVcv (extractorComputedByVcv P) := by
  rw [knowledgeSoundness_iff_vcv, extractorComputedBy_toVcv]

/-- **Knowledge soundness of the extractor a program computes, from VCVio's.** -/
theorem knowledgeSoundness_extractorComputedBy {P : Cost.Machine.Program}
    (h : KnowledgeSoundnessVcv (extractorComputedByVcv P)) :
    KnowledgeSoundness (extractorComputedBy P) :=
  (knowledgeSoundness_extractorComputedBy_iff_vcv P).2 h

/-! ## Completeness -/

theorem completenessBound_eq (Q : ℕ) :
    completenessBoundVcv Q = ENNReal.ofReal (completenessBound Q : ℝ) :=
  (Rpm.ofReal_bound Q 52 82 320 508).symm

theorem completenessBound_nonneg (Q : ℕ) : 0 ≤ completenessBound Q := by
  unfold completenessBound
  positivity

/-- `1/2^256`, read in `ℝ≥0∞`. -/
theorem ofReal_one_div_two_pow_256 :
    ENNReal.ofReal (((1 / 2 ^ 256 : ℚ) : ℚ) : ℝ) = (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  rw [show (((1 / 2 ^ 256 : ℚ) : ℚ) : ℝ) = (2⁻¹ : ℝ) ^ 256 by push_cast; ring,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

/-- **The statement's completeness for a prover is VCVio's.** -/
theorem completenessFor_iff_vcv (P : ProverScript) : CompletenessFor P ↔ CompletenessForVcv P := by
  unfold CompletenessFor CompletenessForVcv
  refine forall_congr' fun program ↦ forall_congr' fun input ↦ forall_congr' fun execution ↦
    forall_congr' fun ρ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ ?_
  rw [← ofReal_one_div_two_pow_256]
  exact Snark.Argument.completenessExperiment_le_iff_vcv leanVmArgument _ _ _ (by positivity)

/-- **The statement's completeness is VCVio's.** -/
theorem completeness_iff_vcv : Completeness ↔ CompletenessVcv :=
  forall_congr' fun P ↦ imp_congr_right fun _ ↦ completenessFor_iff_vcv P

/-- **Completeness from VCVio's.** -/
theorem completeness_of_vcv (h : CompletenessVcv) : Completeness := completeness_iff_vcv.2 h

end LeanVM

end
