module

public import LeanVM.Protocol.ExperimentBridge
public import Common.Probability
public import LeanVM.Ram.ExtractorVcv
import LeanVM.Protocol.WithHashBridge

/-!
# The statement's experiments are VCVio's

`Security/LeanVmSoundness.lean` and `LeanVmCompleteness.lean` state knowledge soundness and completeness
over the statement's model (`Rpm.Comp`, run by `Rpm.run`, probabilities in `Rat`);
`ExperimentVcv.lean` states them in
VCVio, where the proofs are. Through `Common/Probability.lean` (`Rpm.toOracleComp`,
`Rpm.Pr_run_le_iff`, `Rpm.forall_toOracleComp`, `Rpm.queryCostAtMost_permutationCallCost_iff`):

* the verifier and the honest prover over the statement's `π`, read in VCVio, are them over VCVio's
  (`toOracleComp_leanVmVerifier`, `toOracleComp_prove`);
* the adversary's run with its queries recorded (`Rpm.recordQuery`), read in VCVio, is its run with
  VCVio's log, the log read entry by entry as the statement's transcript (`transcriptOfVcv`,
  `toOracleComp_run_interp_recordQuery`);
* so the experiments, read in VCVio and run, are VCVio's (`knowledgeSoundnessExperiment_eq`,
  `completenessExperiment_eq`), the bounds in `Rat` VCVio's in `ℝ≥0∞` (`Rpm.ofReal_bound`),
  and the extractor a program computes reads the same numbers from either transcript (`extractorComputedBy_transcriptOfVcv`).

`knowledgeSoundness_extractorComputedBy_iff_vcv` and `completeness_iff_vcv` conclude.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Compile.Rom
open Common (RandomPermutationOracles OracleQueryLog PermutationQuery)

/-! ## The verifier and the prover over the statement's `π` -/

/-- The two calls answered over the statement's `π`. -/
def keccakCallsOverRpm : QueryImpl KeccakCalls Rpm.Comp
  | .inl x => keccak256With Rpm.queryPermutation x
  | .inr s => Rpm.queryPermutation s

/-- Reading in VCVio commutes with a run of the two calls. -/
theorem toOracleComp_simulateQ {α : Type} (impl : QueryImpl KeccakCalls Rpm.Comp)
    (oa : OracleComp KeccakCalls α) :
    Rpm.toOracleComp (simulateQ impl oa) = simulateQ (fun t ↦ Rpm.toOracleComp (impl t)) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [simulateQ_pure, Rpm.toOracleComp_pure]
  | query_bind t k ih =>
    simp only [simulateQ_query_bind, Rpm.toOracleComp_bind, ih]
    rfl

theorem toOracleComp_keccakCallsOverRpm :
    (fun t ↦ Rpm.toOracleComp (keccakCallsOverRpm t)) = keccakCallsOverQueryPermutation := by
  funext t
  rcases t with x | s
  · exact Rpm.toOracleComp_keccak256With x
  · exact Rpm.toOracleComp_queryPermutation s

/-- **The verifier over the statement's `π`, read in VCVio, is the verifier over VCVio's.** -/
theorem toOracleComp_leanVmVerifier (prog : LeanIsaProgram) (input : PublicInput) (proof : Proof) :
    Rpm.toOracleComp (leanVmVerifier Rpm.queryPermutation prog input proof) =
      leanVmVerifier Common.queryPermutation prog input proof := by
  have h : leanVmVerifier Rpm.queryPermutation prog input proof =
      simulateQ keccakCallsOverRpm
        (verifierWithHash callKeccak256 callKeccakF1600 prog input proof) := by
    rw [verifier_eq_withHash, simulateQ_verifierWithHash]; rfl
  rw [h, toOracleComp_simulateQ, toOracleComp_keccakCallsOverRpm, verifier_queryPermutation]

/-- **The honest prover over the statement's `π`, read in VCVio, is the prover over VCVio's.** -/
theorem toOracleComp_prove (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog)
    (ρ fuel : ℕ) :
    Rpm.toOracleComp (Prover.prove Rpm.queryPermutation prog input t ρ fuel) =
      Prover.prove Common.queryPermutation prog input t ρ fuel := by
  have h : Prover.prove Rpm.queryPermutation prog input t ρ fuel =
      simulateQ keccakCallsOverRpm (proverWithHash prog input t ρ fuel) := by
    rw [Prover.prove_eq_withHash, proverWithHash, simulateQ_proveWithHash]; rfl
  rw [h, toOracleComp_simulateQ, toOracleComp_keccakCallsOverRpm, prover_queryPermutation]

/-- A prover then the verifier, read in VCVio. -/
theorem toOracleComp_proveAndVerify (prog : LeanIsaProgram) (input : PublicInput)
    (prover : Rpm.Comp (Option Proof)) :
    Rpm.toOracleComp (proveAndVerify Rpm.queryPermutation prog input prover) =
      proveAndVerify Common.queryPermutation prog input (Rpm.toOracleComp prover) := by
  simp only [proveAndVerify, Rpm.toOracleComp_bind]
  refine bind_congr fun r ↦ ?_
  cases r with
  | none => rfl
  | some proof => exact toOracleComp_leanVmVerifier prog input proof

/-! ## The adversary's transcript -/

/-- A permutation query of VCVio's as the statement's. -/
def queryOfVcv : PermutationQuery KeccakState → Rpm.PermutationQuery
  | .forward x => .forward x
  | .inverse y => .inverse y

/-- A transcript entry of VCVio's log as the statement's: the same query and answer. -/
def entryOfVcv :
    ((t : RandomPermutationOracles.Domain) × RandomPermutationOracles.Range t) →
      (q : Rpm.Query) × q.Answer
  | ⟨.inl n, u⟩ => ⟨.coin n, u⟩
  | ⟨.inr q, y⟩ => ⟨.permutation (queryOfVcv q), y⟩

/-- VCVio's log as the statement's transcript, entry by entry. -/
def transcriptOfVcv (log : OracleQueryLog) : Rpm.Log := log.map entryOfVcv

/-- **The adversary run with its queries recorded, read in VCVio**, is its run with VCVio's log,
the log read as the statement's transcript. -/
theorem toOracleComp_run_interp_recordQuery {α : Type} (c : Rpm.Comp α) :
    ∀ (transcript : Rpm.Log) (log : OracleQueryLog), transcript = transcriptOfVcv log →
      Rpm.toOracleComp ((c.interp Rpm.recordQuery).run transcript) =
        (fun p ↦ (p.1, transcriptOfVcv p.2)) <$>
          (simulateQ Common.loggedOracles (Rpm.toOracleComp c)).run log := by
  induction c with
  | pure a => rintro _ log rfl; rfl
  | query q k ih =>
    rintro _ log rfl
    have hrec : ∀ L,
        (Rpm.recordQuery q).run L = (fun a ↦ (a, L ++ [⟨q, a⟩])) <$> Rpm.Free.ask q :=
      fun _ ↦ rfl
    have hq : Rpm.toOracleComp (Rpm.Free.query q k) =
        Rpm.askOracle q >>= fun r ↦ Rpm.toOracleComp (k r) := rfl
    have hinterp : (Rpm.Free.query q k).interp Rpm.recordQuery =
        Rpm.recordQuery q >>= fun r ↦ (k r).interp Rpm.recordQuery := rfl
    rw [hinterp, StateT.run_bind, hrec, bind_map_left, Rpm.toOracleComp_bind,
      Rpm.toOracleComp_ask, hq, simulateQ_bind]
    rcases q with n | x | y <;>
    · simp only [Rpm.askOracle, simulateQ_spec_query, Common.loggedOracles, StateT.run_bind, liftM,
        StateT.run_monadLift, bind_assoc, pure_bind, StateT.run_modify, map_bind]
      refine bind_congr fun u ↦ ih u _ _ ?_
      rw [transcriptOfVcv, transcriptOfVcv, List.map_append]
      rfl

/-! ## Knowledge soundness -/

/-- The statement's outcome of VCVio's: its transcript read as the statement's. -/
def ExperimentOutcomeVcv.toOutcome (z : ExperimentOutcomeVcv) : ExperimentOutcome :=
  ⟨z.program, z.input, z.proof, z.accepted, transcriptOfVcv z.transcript⟩

/-- **The statement's knowledge-soundness experiment, read in VCVio and run, is VCVio's**, its
outcome read as the statement's. -/
theorem knowledgeSoundnessExperiment_eq (A : RandomPermutationAdversary) :
    Common.runWithRandomPermutation (Rpm.toOracleComp (knowledgeSoundnessExperiment A)) =
      ExperimentOutcomeVcv.toOutcome <$> knowledgeSoundnessExperimentVcv (Rpm.toOracleComp A) := by
  rw [knowledgeSoundnessExperimentVcv, ← Common.runWithRandomPermutation_map]
  refine congrArg Common.runWithRandomPermutation ?_
  rw [knowledgeSoundnessExperiment, Rpm.toOracleComp_bind,
    toOracleComp_run_interp_recordQuery A [] [] rfl, bind_map_left, map_bind]
  refine bind_congr fun p ↦ ?_
  obtain ⟨⟨⟨⟨prog, input⟩, proof⟩, T⟩⟩ := p
  simp only [Rpm.toOracleComp_bind, toOracleComp_leanVmVerifier, Rpm.toOracleComp_pure, map_bind,
    map_pure]
  rfl

theorem knowledgeSoundnessBound_eq (Q : ℕ) :
    knowledgeSoundnessBoundVcv Q = ENNReal.ofReal (knowledgeSoundnessBound Q : ℝ) :=
  (Rpm.ofReal_bound Q 14 14 128 255).symm

theorem knowledgeSoundnessBound_nonneg (Q : ℕ) : 0 ≤ knowledgeSoundnessBound Q := by
  unfold knowledgeSoundnessBound
  positivity

/-- **A break of VCVio's outcome read as the statement's is a break of VCVio's**, for the extractor
read on VCVio's log as the statement's transcript. -/
theorem breaksKnowledgeSoundness_toOutcome (extractor : StraightLineExtractor)
    (z : ExperimentOutcomeVcv) :
    BreaksKnowledgeSoundness extractor z.toOutcome ↔
      BreaksKnowledgeSoundnessVcv
        (fun prog input T proof ↦ extractor prog input (transcriptOfVcv T) proof) z :=
  Iff.rfl

/-- **The statement's knowledge soundness is VCVio's**, for an extractor read on VCVio's log as the
statement's transcript. -/
theorem knowledgeSoundness_iff_vcv (extractor : StraightLineExtractor) :
    KnowledgeSoundness extractor ↔
      KnowledgeSoundnessVcv fun prog input T proof ↦
        extractor prog input (transcriptOfVcv T) proof := by
  rw [KnowledgeSoundnessVcv, ← Rpm.forall_toOracleComp]
  refine forall_congr' fun A ↦ forall_congr' fun Q ↦ ?_
  rw [Rpm.queryCostAtMost_permutationCallCost_iff,
    Rpm.Pr_run_le_iff _ _ (knowledgeSoundnessBound_nonneg Q), knowledgeSoundnessExperiment_eq,
    prEvent_map, ← knowledgeSoundnessBound_eq]
  simp only [breaksKnowledgeSoundness_toOutcome]

/-! ## The extractor a program computes -/

theorem permutationQueries_transcriptOfVcv (T : OracleQueryLog) :
    permutationQueries (transcriptOfVcv T) =
      (permutationQueriesVcv T).map fun e ↦ (queryOfVcv e.1, e.2) := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    unfold transcriptOfVcv permutationQueries permutationQueriesVcv at ih ⊢
    rcases e with ⟨n | x | y, u⟩ <;> simp [entryOfVcv, queryOfVcv, ih]

/-- **The extractor's input from the statement's transcript is the one from VCVio's log.** -/
theorem encodeLeanVmKnowledgeExtractorInput_transcriptOfVcv (prog : LeanIsaProgram)
    (input : PublicInput) (T : OracleQueryLog) (proof : Proof) :
    CostMachine.encodeLeanVmKnowledgeExtractorInput prog input (transcriptOfVcv T) proof =
      CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T proof := by
  have he : ∀ e : PermutationQuery KeccakState × KeccakState,
      CostMachine.encode (queryOfVcv e.1, e.2) = CostMachine.encode e := by
    rintro ⟨x | y, z⟩ <;> rfl
  have hq : CostMachine.encode (permutationQueries (transcriptOfVcv T)) =
      CostMachine.encode (permutationQueriesVcv T) := by
    rw [permutationQueries_transcriptOfVcv]
    show List.length _ :: _ = List.length _ :: _
    rw [List.length_map, List.flatMap_map]
    exact congrArg _ (List.flatMap_congr fun e _ ↦ he e)
  simp only [CostMachine.encodeLeanVmKnowledgeExtractorInput,
    CostMachine.encodeLeanVmKnowledgeExtractorInputVcv, hq]

/-- **The extractor a program computes reads the same from the statement's transcript as from
VCVio's log.** -/
theorem extractorComputedBy_transcriptOfVcv (P : CostMachine.Program) (prog : LeanIsaProgram)
    (input : PublicInput) (T : OracleQueryLog) (proof : Proof) :
    extractorComputedBy P prog input (transcriptOfVcv T) proof =
      extractorComputedByVcv P prog input T proof := by
  simp only [extractorComputedBy, extractorComputedByVcv,
    encodeLeanVmKnowledgeExtractorInput_transcriptOfVcv, permutationQueries_transcriptOfVcv,
    List.length_map]

theorem extractorComputedBy_comp_transcriptOfVcv (P : CostMachine.Program) :
    (fun prog input T proof ↦ extractorComputedBy P prog input (transcriptOfVcv T) proof) =
      extractorComputedByVcv P := by
  funext prog input T proof
  exact extractorComputedBy_transcriptOfVcv P prog input T proof

/-- **The statement's knowledge soundness of the extractor a program computes is VCVio's.** -/
theorem knowledgeSoundness_extractorComputedBy_iff_vcv (P : CostMachine.Program) :
    KnowledgeSoundness (extractorComputedBy P) ↔
      KnowledgeSoundnessVcv (extractorComputedByVcv P) := by
  rw [knowledgeSoundness_iff_vcv, extractorComputedBy_comp_transcriptOfVcv]

/-- **Knowledge soundness of the extractor a program computes, from VCVio's.** -/
theorem knowledgeSoundness_extractorComputedBy {P : CostMachine.Program}
    (h : KnowledgeSoundnessVcv (extractorComputedByVcv P)) :
    KnowledgeSoundness (extractorComputedBy P) :=
  (knowledgeSoundness_extractorComputedBy_iff_vcv P).2 h

/-! ## Completeness -/

/-- **The statement's completeness experiment, read in VCVio and run, is VCVio's.** -/
theorem completenessExperiment_eq (A : CompletenessAdversary) :
    Common.runWithRandomPermutation (Rpm.toOracleComp (completenessExperiment A)) =
      completenessExperimentVcv (Rpm.toOracleComp A) := by
  rw [completenessExperimentVcv]
  refine congrArg Common.runWithRandomPermutation ?_
  rw [completenessExperiment, Rpm.toOracleComp_bind]
  refine bind_congr fun c ↦ ?_
  simp only [Rpm.toOracleComp_bind, toOracleComp_proveAndVerify, toOracleComp_prove,
    Rpm.toOracleComp_pure]

theorem completenessBound_eq (Q : ℕ) :
    completenessBoundVcv Q = ENNReal.ofReal (completenessBound Q : ℝ) :=
  (Rpm.ofReal_bound Q 52 82 320 508).symm

theorem completenessBound_nonneg (Q : ℕ) : 0 ≤ completenessBound Q := by
  unfold completenessBound
  positivity

/-- **The statement's completeness is VCVio's.** -/
theorem completeness_iff_vcv : Completeness ↔ CompletenessVcv := by
  rw [CompletenessVcv, ← Rpm.forall_toOracleComp]
  refine forall_congr' fun A ↦ forall_congr' fun Q ↦ ?_
  rw [Rpm.queryCostAtMost_permutationCallCost_iff,
    Rpm.Pr_run_le_iff _ _ (completenessBound_nonneg Q), completenessExperiment_eq,
    ← completenessBound_eq]

/-- **Completeness from VCVio's.** -/
theorem completeness_of_vcv (h : CompletenessVcv) : Completeness := completeness_iff_vcv.2 h

end LeanVM

end
