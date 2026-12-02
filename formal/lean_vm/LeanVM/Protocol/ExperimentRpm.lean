module

public import LeanVM.Protocol.ExperimentBridge
public import Common.Probability

/-!
# The statement's experiments are VCVio's

`Statement/LeanVm.lean` states knowledge soundness and completeness over the statement's model
(`Rpm.RpmComp`, run by `Rpm.run`, probabilities in `Rat`); `LeanVM/Protocol/ExperimentVcv.lean`
states them in VCVio, where the proofs are. This module carries the second to the first, through
the generic bridge of `Common/Probability.lean` (`Rpm.toOracleComp`, `Rpm.Pr_run_le`,
`Rpm.queryCostAtMost_permutationCallCost_iff`):

* the verifier and the honest prover over the statement's `π`, read in VCVio, are them over VCVio's
  (`toOracleComp_leanVmVerifier`, `toOracleComp_prove`): both are the two-call forms run by the two
  calls over `π` (`ExperimentBridge.lean`), and reading in VCVio commutes with that run
  (`toOracleComp_simulateQ`);
* the adversary's run with its queries recorded (`recordQuery`), read in VCVio, is its run with
  VCVio's log (`Common.loggedOracles`), the log read as the statement's transcript
  (`transcriptOfVcv`, entry by entry the same query and answer):
  `toOracleComp_run_interp_recordQuery`;
* so the statement's experiments, read in VCVio and run, are VCVio's
  (`knowledgeSoundnessExperiment_eq`, `completenessExperiment_eq`), and the bounds in `Rat` are
  VCVio's in `ℝ≥0∞` (`knowledgeSoundnessBound_eq`, `completenessBound_eq`);
* the extractor a program computes reads the same numbers from the statement's transcript as from
  VCVio's log (`extractorComputedBy_transcriptOfVcv`).

`knowledgeSoundness_of_vcv`, `knowledgeSoundness_extractorComputedBy` and `completeness_of_vcv`
conclude.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Compile.Rom
open Common (RandomPermutationOracles OracleQueryLog PermutationQuery)

/-! ## The verifier and the prover over the statement's `π` -/

/-- **The two calls answered over the statement's `π`**: Keccak-256 the sponge over
`Rpm.queryPermutation`, Keccak-f[1600] `Rpm.queryPermutation`. -/
def keccakCallsOverRpm : QueryImpl KeccakCalls Rpm.RpmComp
  | .inl x => keccak256With Rpm.queryPermutation x
  | .inr s => Rpm.queryPermutation s

/-- **Reading in VCVio commutes with a run of the two calls.** -/
theorem toOracleComp_simulateQ {α : Type} (impl : QueryImpl KeccakCalls Rpm.RpmComp)
    (oa : OracleComp KeccakCalls α) :
    Rpm.toOracleComp (simulateQ impl oa) = simulateQ (fun t ↦ Rpm.toOracleComp (impl t)) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [simulateQ_pure, Rpm.toOracleComp_pure]
  | query_bind t k ih =>
    simp only [simulateQ_query_bind, Rpm.toOracleComp_bind, ih]
    rfl

/-- The two calls over the statement's `π`, read in VCVio, are the two calls over VCVio's. -/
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

/-- **A prover then the verifier, read in VCVio**, is the prover read in VCVio, then the verifier
over VCVio's `π`. -/
theorem toOracleComp_proveAndVerify (prog : LeanIsaProgram) (input : PublicInput)
    (prover : Rpm.RpmComp (Option Proof)) :
    Rpm.toOracleComp (proveAndVerify Rpm.queryPermutation prog input prover) =
      proveAndVerify Common.queryPermutation prog input (Rpm.toOracleComp prover) := by
  simp only [proveAndVerify, Rpm.toOracleComp_bind]
  refine bind_congr fun r ↦ ?_
  cases r with
  | none => rfl
  | some proof => exact toOracleComp_leanVmVerifier prog input proof

/-! ## The adversary's transcript -/

/-- A transcript entry of VCVio's log as the statement's: the same query and answer. -/
def entryOfVcv :
    ((t : RandomPermutationOracles.Domain) × RandomPermutationOracles.Range t) →
      (q : Rpm.Query) × q.Answer
  | ⟨.inl n, u⟩ => ⟨.coin n, u⟩
  | ⟨.inr (.forward x), y⟩ => ⟨.forward x, y⟩
  | ⟨.inr (.inverse y), x⟩ => ⟨.inverse y, x⟩

/-- **VCVio's log as the statement's transcript**, entry by entry. -/
def transcriptOfVcv (log : OracleQueryLog) : RpmLog := log.map entryOfVcv

/-- **The adversary run with its queries recorded, read in VCVio**, is its run with VCVio's log,
the log read as the statement's transcript. -/
theorem toOracleComp_run_interp_recordQuery {α : Type} (c : Rpm.RpmComp α) :
    ∀ (transcript : RpmLog) (log : OracleQueryLog), transcript = transcriptOfVcv log →
      Rpm.toOracleComp ((c.interp recordQuery).run transcript) =
        (fun p ↦ (p.1, transcriptOfVcv p.2)) <$>
          (simulateQ Common.loggedOracles (Rpm.toOracleComp c)).run log := by
  induction c with
  | pure a => rintro _ log rfl; rfl
  | query q k ih =>
    rintro _ log rfl
    have hrec : ∀ L, (recordQuery q).run L = (fun a ↦ (a, L ++ [⟨q, a⟩])) <$> Rpm.Comp.ask q :=
      fun _ ↦ rfl
    have hq : Rpm.toOracleComp (Rpm.Comp.query q k) =
        Rpm.askOracle q >>= fun r ↦ Rpm.toOracleComp (k r) := rfl
    have hinterp : (Rpm.Comp.query q k).interp recordQuery =
        recordQuery q >>= fun r ↦ (k r).interp recordQuery := rfl
    rw [hinterp, StateT.run_bind, hrec, bind_map_left, Rpm.toOracleComp_bind, Rpm.toOracleComp_ask, hq,
      simulateQ_bind]
    rcases q with n | x | y <;>
    · simp only [Rpm.askOracle, simulateQ_spec_query, Common.loggedOracles, StateT.run_bind, liftM,
        StateT.run_monadLift, bind_assoc, pure_bind, StateT.run_modify, map_bind]
      refine bind_congr fun u ↦ ih u _ _ ?_
      rw [transcriptOfVcv, transcriptOfVcv, List.map_append]
      rfl

/-! ## The bounds in `Rat` read in `ℝ≥0∞` -/

private theorem ofRealRat_add {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal ((x + y : Rat) : ℝ) = ENNReal.ofReal (x : ℝ) + ENNReal.ofReal (y : ℝ) := by
  rw [Rat.cast_add, ENNReal.ofReal_add (Rat.cast_nonneg.mpr hx) (Rat.cast_nonneg.mpr hy)]

private theorem ofRealRat_mul {x : Rat} (y : Rat) (hx : 0 ≤ x) :
    ENNReal.ofReal ((x * y : Rat) : ℝ) = ENNReal.ofReal (x : ℝ) * ENNReal.ofReal (y : ℝ) := by
  rw [Rat.cast_mul, ENNReal.ofReal_mul (Rat.cast_nonneg.mpr hx)]

private theorem ofRealRat_pow {x : Rat} (n : ℕ) (hx : 0 ≤ x) :
    ENNReal.ofReal ((x ^ n : Rat) : ℝ) = ENNReal.ofReal (x : ℝ) ^ n := by
  rw [Rat.cast_pow, ENNReal.ofReal_pow (Rat.cast_nonneg.mpr hx)]

private theorem ofRealRat_div_two_pow (x : Rat) (k : ℕ) :
    ENNReal.ofReal ((x / 2 ^ k : Rat) : ℝ) = ENNReal.ofReal (x : ℝ) * (2 : ℝ≥0∞)⁻¹ ^ k := by
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, div_eq_mul_inv, ENNReal.inv_pow]

private theorem ofRealRat_natCast (n : ℕ) : ENNReal.ofReal ((n : Rat) : ℝ) = n := by
  rw [Rat.cast_natCast, ENNReal.ofReal_natCast]

private theorem ofRealRat_two : ENNReal.ofReal ((2 : Rat) : ℝ) = 2 := by
  rw [Rat.cast_ofNat, ENNReal.ofReal_ofNat]

private theorem ofRealRat_five : ENNReal.ofReal ((5 : Rat) : ℝ) = 5 := by
  rw [Rat.cast_ofNat, ENNReal.ofReal_ofNat]

/-- **A bound `(Q + a) / 2^k + c (Q + b)² / 2^l` of `Rat`, read in `ℝ≥0∞`**, is
`(Q + a) · 2^-k + c (Q + b)² · 2^-l`, for `c` one or five, as the statement's bounds have it. -/
theorem ofReal_bound (Q a b k l : ℕ) :
    ENNReal.ofReal (((((Q : Rat) + 2 ^ a) / 2 ^ k + ((Q : Rat) + 2 ^ b) ^ 2 / 2 ^ l : Rat)) : ℝ) =
      (Q + 2 ^ a : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k + (Q + 2 ^ b : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ l ∧
    ENNReal.ofReal (((((Q : Rat) + 2 ^ a) / 2 ^ k + 5 * ((Q : Rat) + 2 ^ b) ^ 2 / 2 ^ l : Rat)) :
        ℝ) =
      (Q + 2 ^ a : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k + 5 * (Q + 2 ^ b : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ l := by
  constructor <;>
  · rw [ofRealRat_add (by positivity) (by positivity), ofRealRat_div_two_pow, ofRealRat_div_two_pow]
    simp (disch := positivity) only [ofRealRat_mul, ofRealRat_pow, ofRealRat_add, ofRealRat_natCast,
      ofRealRat_two, ofRealRat_five]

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

/-- The bound `(Q + 2^14) · 2^-125 + 5 (Q + 2^14)² · 2^-256` of `ℝ≥0∞` is the statement's of
`Rat`. -/
theorem knowledgeSoundnessBound_eq (Q : ℕ) :
    knowledgeSoundnessBoundVcv Q = ENNReal.ofReal (knowledgeSoundnessBound Q : ℝ) :=
  (ofReal_bound Q 14 14 125 256).2.symm

theorem knowledgeSoundnessBound_nonneg (Q : ℕ) : 0 ≤ knowledgeSoundnessBound Q := by
  unfold knowledgeSoundnessBound
  positivity

/-- **Knowledge soundness from VCVio's**, for an extractor that reads VCVio's log as the
statement's transcript. -/
theorem knowledgeSoundness_of_vcv {extractor : StraightLineExtractor}
    (h : KnowledgeSoundnessVcv fun prog input T proof ↦
      extractor prog input (transcriptOfVcv T) proof) :
    KnowledgeSoundness extractor := by
  intro A Q hQ
  rw [Rpm.queryCostAtMost_permutationCallCost_iff] at hQ
  refine Rpm.Pr_run_le _ _ (knowledgeSoundnessBound_nonneg Q) ?_
  rw [knowledgeSoundnessExperiment_eq, prEvent_map, ← knowledgeSoundnessBound_eq]
  exact h _ Q hQ

/-! ## The extractor a program computes -/

/-- A permutation query of VCVio's as the statement's. -/
def queryOfVcv : PermutationQuery KeccakState → Rpm.Query
  | .forward x => .forward x
  | .inverse y => .inverse y

/-- The statement's transcript's permutation queries are VCVio's log's. -/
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

/-- **The extractor a program computes on the statement's transcript is the one on VCVio's log.** -/
theorem extractorComputedBy_transcriptOfVcv (P : CostMachine.Program) (prog : LeanIsaProgram)
    (input : PublicInput) (T : OracleQueryLog) (proof : Proof) :
    extractorComputedBy P prog input (transcriptOfVcv T) proof =
      extractorComputedByVcv P prog input T proof := by
  simp only [extractorComputedBy, extractorComputedByVcv,
    encodeLeanVmKnowledgeExtractorInput_transcriptOfVcv, permutationQueries_transcriptOfVcv,
    List.length_map]

/-- **Knowledge soundness of the extractor a program computes, from VCVio's.** -/
theorem knowledgeSoundness_extractorComputedBy {P : CostMachine.Program}
    (h : KnowledgeSoundnessVcv (extractorComputedByVcv P)) :
    KnowledgeSoundness (extractorComputedBy P) :=
  knowledgeSoundness_of_vcv (by
    have e : (fun prog input T proof ↦ extractorComputedBy P prog input (transcriptOfVcv T) proof) =
        extractorComputedByVcv P := by
      funext prog input T proof
      exact extractorComputedBy_transcriptOfVcv P prog input T proof
    exact e ▸ h)

/-- **VCVio's knowledge soundness from the statement's**, for an extractor that reads VCVio's log as
the statement's transcript. -/
theorem knowledgeSoundnessVcv_of {extractor : StraightLineExtractor}
    (h : KnowledgeSoundness extractor) :
    KnowledgeSoundnessVcv fun prog input T proof ↦ extractor prog input (transcriptOfVcv T) proof := by
  classical
  intro A Q hQ
  obtain ⟨A, rfl⟩ := Rpm.exists_toOracleComp A
  rw [← Rpm.queryCostAtMost_permutationCallCost_iff] at hQ
  have e := Rpm.Pr_run (knowledgeSoundnessExperiment A) (BreaksKnowledgeSoundness extractor)
  rw [knowledgeSoundnessExperiment_eq, prEvent_map] at e
  rw [knowledgeSoundnessBound_eq]
  calc _ = ENNReal.ofReal (Rpm.Pr (Rpm.run (knowledgeSoundnessExperiment A))
          (BreaksKnowledgeSoundness extractor) : ℝ) := by rw [e]; rfl
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by exact_mod_cast h A Q hQ)

/-- **The statement's knowledge soundness of the extractor a program computes is VCVio's**, the
same statement in the two models. -/
theorem knowledgeSoundness_extractorComputedBy_iff (P : CostMachine.Program) :
    KnowledgeSoundness (extractorComputedBy P) ↔ KnowledgeSoundnessVcv (extractorComputedByVcv P) := by
  have e : (fun prog input T proof ↦ extractorComputedBy P prog input (transcriptOfVcv T) proof) =
      extractorComputedByVcv P := by
    funext prog input T proof
    exact extractorComputedBy_transcriptOfVcv P prog input T proof
  exact ⟨fun h ↦ e ▸ knowledgeSoundnessVcv_of h, knowledgeSoundness_extractorComputedBy⟩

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

/-- The bound `(Q + 2^52) · 2^-320 + (Q + 2^82)² · 2^-508` of `ℝ≥0∞` is the statement's of `Rat`. -/
theorem completenessBound_eq (Q : ℕ) :
    completenessBoundVcv Q = ENNReal.ofReal (completenessBound Q : ℝ) :=
  (ofReal_bound Q 52 82 320 508).1.symm

theorem completenessBound_nonneg (Q : ℕ) : 0 ≤ completenessBound Q := by
  unfold completenessBound
  positivity

/-- **Completeness from VCVio's.** -/
theorem completeness_of_vcv (h : CompletenessVcv) : Completeness := by
  intro A Q hQ
  rw [Rpm.queryCostAtMost_permutationCallCost_iff] at hQ
  refine Rpm.Pr_run_le _ _ (completenessBound_nonneg Q) ?_
  rw [completenessExperiment_eq, ← completenessBound_eq]
  exact h _ Q hQ

/-- **VCVio's completeness bound at an adversary read in VCVio, from the statement's
completeness.** -/
theorem completenessVcv_toOracleComp (h : Completeness) {A : CompletenessAdversary} {Q : ℕ}
    (hQ : A.QueryCostAtMost Rpm.permutationCallCost Q) :
    Pr{let outcome ← completenessExperimentVcv (Rpm.toOracleComp A)}[
      outcome.1.Valid ∧ outcome.2 = false] ≤ completenessBoundVcv Q := by
  classical
  rw [← completenessExperiment_eq, ← Rpm.Pr_run, completenessBound_eq]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast h A Q hQ)

/-- **The statement's completeness is VCVio's**, the same statement in the two models. -/
theorem completeness_iff_vcv : Completeness ↔ CompletenessVcv := by
  refine ⟨fun h A Q hQ ↦ ?_, completeness_of_vcv⟩
  obtain ⟨A, rfl⟩ := Rpm.exists_toOracleComp A
  rw [← Rpm.queryCostAtMost_permutationCallCost_iff] at hQ
  exact completenessVcv_toOracleComp h hQ

end LeanVM

end
