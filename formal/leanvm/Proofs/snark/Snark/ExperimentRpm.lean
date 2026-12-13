/-
  Snark.ExperimentRpm

  The SNARK notion's knowledge soundness over the statement's model is VCVio's: the experiments
  read in VCVio and run agree, the bound in `Rat` read in `ℝ≥0∞`.
-/

module

public import Theory.Snark.Vcv
public import Common.Probability
public import Snark.Compiler.Bcs.Calls
public import Snark.Compiler.Bcs.Complete

/-!
# The statement's experiments are VCVio's

`Security/Snark.lean` states knowledge soundness over the statement's model (`Rpm.Comp`, run by
`Rpm.run`, probabilities in `Rat`); `Theory/Snark/Vcv.lean` states it in VCVio, where the proofs
are. Through `Common/Probability.lean` (`Rpm.toOracleComp`, `Rpm.Pr_run_le_iff`,
`Rpm.forall_toOracleComp`, `Rpm.queryCostAtMost_permutationCallCost_iff`):

* an argument's verifier over the statement's `π`, read in VCVio, is the verifier over VCVio's
  (`Argument.toOracleComp_verifier`): both are the random-oracle theorem's verifier with the two
  calls answered over `π`;
* the adversary's run with its queries recorded (`Rpm.recordQuery`), read in VCVio, is its run with
  VCVio's log, the log read entry by entry as the statement's transcript (`logOfVcv`,
  `toOracleComp_run_interp_recordQuery`);
* likewise the compiled script (`Argument.toOracleComp_prover`), so a completeness bound is
  VCVio's (`Argument.completenessExperiment_le_iff_vcv`);
* so the knowledge-soundness experiment, read in VCVio and run, is VCVio's
  (`Argument.knowledgeExperiment_eq`), and knowledge soundness for an extractor is VCVio's for the
  extractor read on VCVio's log (`StraightLineExtractor.toVcv`), the bound in `Rat` VCVio's in
  `ℝ≥0∞`
  (`Argument.knowledgeSound_iff_vcv`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Snark

open Common.Parameters Common Common.KeccakHash Iop
open Iop.Prover (Script)
open Common (RandomPermutationOracles OracleQueryLog PermutationQuery)

/-! ## The verifier over the statement's `π` -/

/-- The two calls answered over the statement's `π`. -/
def keccakCallsOverRpm : QueryImpl KeccakCalls _root_.Rpm.Comp
  | .inl x => keccak256With _root_.Rpm.queryPermutation x
  | .inr s => _root_.Rpm.queryPermutation s

/-- Reading in VCVio commutes with a run of the two calls. -/
theorem toOracleComp_simulateQ {α : Type} (impl : QueryImpl KeccakCalls _root_.Rpm.Comp)
    (oa : OracleComp KeccakCalls α) :
    _root_.Rpm.toOracleComp (simulateQ impl oa) =
      simulateQ (fun t ↦ _root_.Rpm.toOracleComp (impl t)) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [simulateQ_pure, _root_.Rpm.toOracleComp_pure]
  | query_bind t k ih =>
    simp only [simulateQ_query_bind, _root_.Rpm.toOracleComp_bind, ih]
    rfl

theorem toOracleComp_keccakCallsOverRpm :
    (fun t ↦ _root_.Rpm.toOracleComp (keccakCallsOverRpm t)) = keccakCallsOverQueryPermutation := by
  funext t
  rcases t with x | s
  · exact _root_.Rpm.toOracleComp_keccak256With x
  · exact _root_.Rpm.toOracleComp_queryPermutation s

/-- The verifier over the statement's `π` is the random-oracle theorem's verifier with the two
calls answered over it. -/
theorem Argument.verifier_rpm (A : Argument) (x : A.Statement) (proof : Proof) :
    A.verifier _root_.Rpm.queryPermutation x proof =
      simulateQ keccakCallsOverRpm (Rom.verifierComp (A.seeding.toSeed x) (A.program x) proof) := by
  rw [Rom.simulateQ_verify]
  simp only [Argument.verifier, Rom.verify, Seeding.seedWith_eq, runProof_eq_withHash]
  rfl

/-- **The verifier over the statement's `π`, read in VCVio, is the verifier over VCVio's.** -/
theorem Argument.toOracleComp_verifier (A : Argument) (x : A.Statement) (proof : Proof) :
    _root_.Rpm.toOracleComp (A.verifier _root_.Rpm.queryPermutation x proof) =
      A.verifier Common.queryPermutation x proof := by
  rw [A.verifier_rpm, toOracleComp_simulateQ, toOracleComp_keccakCallsOverRpm,
    A.verifier_queryPermutation]

/-! ## The adversary's transcript -/

/-- A permutation query of VCVio's as the statement's. -/
def queryOfVcv : PermutationQuery KeccakState → _root_.Rpm.PermutationQuery
  | .forward x => .forward x
  | .inverse y => .inverse y

/-- **The adversary run with its queries recorded, read in VCVio**, is its run with VCVio's log,
the log read as the statement's transcript. -/
theorem toOracleComp_run_interp_recordQuery {α : Type} (c : _root_.Rpm.Comp α) :
    ∀ (transcript : _root_.Rpm.Log) (log : OracleQueryLog), transcript = logOfVcv log →
      _root_.Rpm.toOracleComp ((c.interp _root_.Rpm.recordQuery).run transcript) =
        (fun p ↦ (p.1, logOfVcv p.2)) <$>
          (simulateQ Common.loggedOracles (_root_.Rpm.toOracleComp c)).run log := by
  induction c with
  | pure a => rintro _ log rfl; rfl
  | query q k ih =>
    rintro _ log rfl
    have hrec : ∀ L, (_root_.Rpm.recordQuery q).run L =
        (fun a ↦ (a, L ++ [⟨q, a⟩])) <$> _root_.Rpm.Free.ask q :=
      fun _ ↦ rfl
    have hq : _root_.Rpm.toOracleComp (_root_.Rpm.Free.query q k) =
        _root_.Rpm.askOracle q >>= fun r ↦ _root_.Rpm.toOracleComp (k r) := rfl
    have hinterp : (_root_.Rpm.Free.query q k).interp _root_.Rpm.recordQuery =
        _root_.Rpm.recordQuery q >>= fun r ↦ (k r).interp _root_.Rpm.recordQuery := rfl
    rw [hinterp, StateT.run_bind, hrec, bind_map_left, _root_.Rpm.toOracleComp_bind,
      _root_.Rpm.toOracleComp_ask, hq, simulateQ_bind]
    rcases q with n | x | y <;>
    · simp only [_root_.Rpm.askOracle, simulateQ_spec_query, Common.loggedOracles,
        StateT.run_bind, liftM, StateT.run_monadLift, bind_assoc, pure_bind, StateT.run_modify,
        map_bind]
      refine bind_congr fun u ↦ ih u _ _ ?_
      rw [logOfVcv, logOfVcv, List.map_append]
      rfl

/-! ## Knowledge soundness -/

/-- The statement's outcome of VCVio's: its transcript read as the statement's. -/
def OutcomeVcv.toOutcome {X : Type} (z : OutcomeVcv X) : Outcome X :=
  ⟨z.statement, z.proof, z.accepted, logOfVcv z.transcript⟩

/-- **The statement's knowledge-soundness experiment, read in VCVio and run, is VCVio's**, its
outcome read as the statement's. -/
theorem Argument.knowledgeExperiment_eq (A : Argument) (adversary : Adversary A.Statement) :
    Common.runWithRandomPermutation (_root_.Rpm.toOracleComp (A.knowledgeExperiment adversary)) =
      OutcomeVcv.toOutcome <$> A.knowledgeExperimentVcv (_root_.Rpm.toOracleComp adversary) := by
  rw [Argument.knowledgeExperimentVcv, ← Common.runWithRandomPermutation_map]
  refine congrArg Common.runWithRandomPermutation ?_
  rw [Argument.knowledgeExperiment, _root_.Rpm.toOracleComp_bind,
    toOracleComp_run_interp_recordQuery adversary [] [] rfl, bind_map_left, map_bind]
  refine bind_congr fun p ↦ ?_
  obtain ⟨⟨x, proof⟩, T⟩ := p
  simp only [_root_.Rpm.toOracleComp_bind, A.toOracleComp_verifier, _root_.Rpm.toOracleComp_pure,
    map_bind, map_pure]
  rfl

/-- **The statement's knowledge soundness is VCVio's**, for the extractor read on VCVio's log as
the statement's transcript, and a nonnegative bound in `Rat` read in `ℝ≥0∞`. -/
theorem Argument.knowledgeSound_iff_vcv (A : Argument) {W : A.Statement → Type}
    (Relation : (x : A.Statement) → W x → Prop) (extractor : StraightLineExtractor A.Statement W)
    {bound : ℕ → Rat} (hb : ∀ Q, 0 ≤ bound Q) :
    A.KnowledgeSound Relation extractor bound ↔
      A.KnowledgeSoundVcv Relation extractor.toVcv fun Q ↦ ENNReal.ofReal (bound Q : ℝ) := by
  rw [Argument.KnowledgeSoundVcv, ← _root_.Rpm.forall_toOracleComp]
  refine forall_congr' fun adversary ↦ forall_congr' fun Q ↦ ?_
  rw [_root_.Rpm.queryCostAtMost_permutationCallCost_iff,
    _root_.Rpm.Pr_run_le_iff _ _ (hb Q), A.knowledgeExperiment_eq, prEvent_map]
  rfl

/-! ## Completeness -/

/-- The compiled script over the statement's `π` is the specification's honest prover of its
replay, with the two calls answered over it. -/
theorem Argument.prover_rpm (A : Argument) (script : Script Unit) (x : A.Statement)
    (fuel : ℕ) :
    A.prover _root_.Rpm.queryPermutation script x fuel =
      simulateQ keccakCallsOverRpm
        (Rom.honestComp? (A.seeding.toSeed x) (A.program x) (Strategy.ofScript script 0) fuel) := by
  simp only [Rom.honestComp?, simulateQ_bind, Rom.simulateQ_seedRun, simulateQ_proveM,
    Argument.prover, Seeding.seedWith_eq, Snark.Prover.runScript_eq_withHash,
    Snark.Prover.runScript_eq_proveM]
  rfl

/-- **The compiled script over the statement's `π`, read in VCVio, is the compiled script over
VCVio's.** -/
theorem Argument.toOracleComp_prover (A : Argument) (script : Script Unit)
    (x : A.Statement) (fuel : ℕ) :
    _root_.Rpm.toOracleComp (A.prover _root_.Rpm.queryPermutation script x fuel) =
      A.prover Common.queryPermutation script x fuel := by
  rw [A.prover_rpm, toOracleComp_simulateQ, toOracleComp_keccakCallsOverRpm,
    A.prover_queryPermutation]

/-- **The statement's completeness experiment, read in VCVio, is VCVio's game.** -/
theorem Argument.toOracleComp_completenessExperiment (A : Argument)
    (script : Script Unit) (x : A.Statement) (fuel : ℕ) :
    _root_.Rpm.toOracleComp (A.completenessExperiment script x fuel) = (do
      match ← A.prover Common.queryPermutation script x fuel with
      | none => pure false
      | some proof => A.verifier Common.queryPermutation x proof) := by
  simp only [Argument.completenessExperiment, _root_.Rpm.toOracleComp_bind, A.toOracleComp_prover]
  refine bind_congr fun r ↦ ?_
  cases r with
  | none => rfl
  | some proof => exact A.toOracleComp_verifier x proof

/-- **A bound on the statement's completeness experiment is VCVio's**, a nonnegative bound in `Rat`
read in `ℝ≥0∞`. -/
theorem Argument.completenessExperiment_le_iff_vcv (A : Argument) (script : Script Unit)
    (x : A.Statement) (fuel : ℕ) {b : Rat} (hb : 0 ≤ b) :
    _root_.Rpm.Pr (_root_.Rpm.run (A.completenessExperiment script x fuel)) (· = false) ≤ b ↔
      Pr{let v ← A.completenessExperimentVcv script x fuel}[v = false] ≤ ENNReal.ofReal (b : ℝ) := by
  rw [_root_.Rpm.Pr_run_le_iff _ _ hb, A.toOracleComp_completenessExperiment]
  rfl

/-- The permutation queries of VCVio's log read as the statement's transcript are its permutation
queries, each read as the statement's. -/
theorem permutationQueries_logOfVcv (T : OracleQueryLog) :
    permutationQueries (logOfVcv T) =
      (permutationQueriesVcv T).map fun e ↦ (queryOfVcv e.1, e.2) := by
  unfold permutationQueries logOfVcv permutationQueriesVcv
  rw [List.filterMap_map, List.map_filterMap]
  congr 1
  funext e
  rcases e with ⟨n | x | y, u⟩ <;> rfl

end Snark

end
