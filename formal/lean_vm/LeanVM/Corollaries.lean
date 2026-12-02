module

public import Statement.Theorems
public import Statement.Corollaries
public import LeanVM.Guest.Batch.Node
public import LeanVM.Protocol.ExperimentRpm
import LeanVM.Protocol.EndToEnd.Complete.Fixed
import Common.QueryCost
public import Common.RandomPermutation

public section

namespace LeanVM.Guest.Completeness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node

/-- The execution the guest's prover proves on a choice: `guestExecution`'s, or any where the
executor stops. -/
def GuestChoice.execution (c : GuestChoice) : Execution guestProgram :=
  (guestExecution guestProgram c.statement c.witness).toOption.getD ⟨0, fun _ ↦ 0, 0⟩

/-- The completeness choice of a guest choice: the guest program on the statement's digest, at
the choice's execution and rate. -/
def GuestChoice.toChoice (c : GuestChoice) : CompletenessChoice :=
  ⟨guestProgram, PublicInput.ofDigest (statementDigest (deployedIv guestProgram) c.statement),
    c.execution, c.ρ⟩

/-- **A guest choice in scope is a completeness choice in scope, its prover the honest one**: the
executor's run is a valid execution within the cap (`GuestExecutionComplete`, no child's openings
colliding), which `guestProve` proves with the honest prover. -/
theorem GuestChoice.toChoice_valid (hE : GuestExecutionComplete) {c : GuestChoice} (hc : c.Valid) :
    c.toChoice.Valid ∧
      guestProve Common.queryPermutation guestProgram c.statement c.witness c.ρ (2 ^ 35) =
        Prover.prove Common.queryPermutation c.toChoice.program c.toChoice.input
          c.toChoice.execution c.toChoice.ρ (2 ^ 35) := by
  obtain ⟨hrel, hlim, hρ1, hρ4, hnc⟩ := hc
  obtain ⟨t, he, hv, hsz⟩ := (hE c.statement c.witness hrel hlim).resolve_right
    fun ⟨child, hchild, hcol⟩ ↦ hnc child hchild hcol
  have hx : c.execution = t := by
    rw [GuestChoice.execution, he]
    rfl
  rw [GuestChoice.toChoice, hx]
  exact ⟨⟨hv, hsz, hρ1, hρ4⟩, by rw [guestProve, he]⟩

end LeanVM.Guest.Completeness

namespace LeanVM.Guest.Completeness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node
open OracleComp

/-- The guest's prover over the statement's `π`, read in VCVio, is the guest's prover over
VCVio's. -/
theorem toOracleComp_guestProve (guest : LeanIsaProgram) (s : NodeStatement) (w : NodeWitness)
    (ρ fuel : ℕ) :
    Rpm.toOracleComp (guestProve Rpm.queryPermutation guest s w ρ fuel) =
      guestProve Common.queryPermutation guest s w ρ fuel := by
  unfold guestProve
  generalize guestExecution guest s w = r
  cases r with
  | ok t => exact toOracleComp_prove _ _ _ _ _
  | error _ => rfl

/-- **The guest completeness experiment, read in VCVio and run**, is the adversary read in VCVio,
then the guest's prover and the verifier over VCVio's `π`, at the choice's completeness choice. -/
theorem guestCompletenessExperiment_eq (B : Rpm.RpmComp GuestChoice) :
    Common.runWithRandomPermutation (Rpm.toOracleComp (guestCompletenessExperiment B)) =
      Common.runWithRandomPermutation do
        let c ← Rpm.toOracleComp B
        let accepted ← proveAndVerify Common.queryPermutation c.toChoice.program c.toChoice.input
          (guestProve Common.queryPermutation guestProgram c.statement c.witness c.ρ (2 ^ 35))
        return (c, accepted) := by
  refine congrArg Common.runWithRandomPermutation ?_
  rw [guestCompletenessExperiment, Rpm.toOracleComp_bind]
  refine bind_congr fun c ↦ ?_
  simp only [Rpm.toOracleComp_bind, toOracleComp_proveAndVerify, toOracleComp_guestProve,
    Rpm.toOracleComp_pure]
  rfl

end LeanVM.Guest.Completeness

open OracleComp LeanVM.Guest LeanVM.Guest.Completeness in
/-- **The corollaries follow from the end theorems**, field by field: `aggregateSound` from
`leanVmKnowledgeSoundness`, `guestKnowledgeSoundness` and `statementDigestBinds` (an accepted proof
whose extracted execution decodes, by `guestKnowledgeSoundness`, to a statement of the accepted
digest, which `statementDigestBinds` identifies with the accepted statement or turns into a
collision: the event is within `leanVmKnowledgeSoundness`'s, `Rpm.Pr_mono`); `guestProverComplete`
from `guestExecutionComplete` and `leanVmCompleteness` at the adversary's choices mapped to
completeness choices (`completeness_of_choice`, in VCVio, where `leanVmCompleteness` bounds the
experiment at the mapped adversary read in VCVio, `completenessVcv_toOracleComp`: on a choice in
scope the guest's prover proves the execution the executor returns with the honest prover). -/
theorem LeanVM.corollaries_of_theorems {extractorProgram decoderProgram : LeanVM.CostMachine.Program}
    (h : Statement.Theorems (leanVmKnowledgeExtractor := extractorProgram)
      (guestWitnessDecoder := decoderProgram)) :
    Statement.Corollaries (leanVmKnowledgeExtractor := extractorProgram)
      (guestWitnessDecoder := decoderProgram) where
  aggregateSound := by
    intro A Q hA
    refine le_trans (Rpm.Pr_mono _ ?_) (h.leanVmKnowledgeSoundness A Q hA)
    rintro ⟨prog, input, π, b, T⟩ ⟨s, hb, hprog, hpub, hs, hno⟩
    dsimp only at hprog
    subst hprog
    refine ⟨hb, ?_⟩
    rintro ⟨t, hx, hv⟩
    obtain ⟨d, hdec, hd, hrel⟩ := h.guestKnowledgeSoundness input t hv
    refine hno ⟨t, d, hx, hdec, ?_⟩
    rcases h.statementDigestBinds _ _ _ _
        (hrel.hasBytecodeShape.trans hs.hasBytecodeShape.symm) (hd.trans hpub) with ⟨h1, h2⟩ | hc
    · exact Or.inl ⟨h1, h2, h1 ▸ h2 ▸ hrel⟩
    · exact Or.inr hc
  guestProverComplete B Q hB := by
    have hmap : (GuestChoice.toChoice <$> B).QueryCostAtMost Rpm.permutationCallCost Q := by
      rw [Rpm.queryCostAtMost_permutationCallCost_iff] at hB ⊢
      rw [Rpm.toOracleComp_map]
      exact Common.isWeightBound_map _ hB
    have hc := completenessVcv_toOracleComp h.leanVmCompleteness hmap
    rw [Rpm.toOracleComp_map] at hc
    refine Rpm.Pr_run_le _ _ (completenessBound_nonneg Q) ?_
    rw [guestCompletenessExperiment_eq, ← completenessBound_eq]
    exact LeanVM.completeness_of_choice GuestChoice.toChoice
      (fun c ↦ guestProve Common.queryPermutation guestProgram c.statement c.witness c.ρ (2 ^ 35))
      GuestChoice.Valid (fun _ hc ↦ GuestChoice.toChoice_valid h.guestExecutionComplete hc) hc

/-! ## The corollaries in VCVio's model

`AggregateSoundVcv`, `guestCompletenessExperimentVcv` and `GuestProverCompleteVcv` are the
corollaries written over VCVio's oracle computations, with their bounds in `ℝ≥0∞`; each is
equivalent to the statement's (`aggregateSound_iff_vcv`, `guestProverComplete_iff_vcv`, `corollaries_iff_vcv`). -/

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

open OracleComp OracleSpec in
/-- `AggregateSound` in VCVio's model. -/
def AggregateSoundVcv (guestWitnessDecoder : LeanVM.CostMachine.Program)
    (extractor : StraightLineExtractorVcv) : Prop :=
  ∀ (adversary : RandomPermutationAdversaryVcv) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let outcome ← knowledgeSoundnessExperimentVcv adversary}[∃ statement : NodeStatement,
      outcome.accepted ∧ outcome.program = Guest.guestProgram ∧
      publicInputDigest outcome.input =
        statementDigest (deployedIv Guest.guestProgram) statement ∧
      statement.deferredClaim.HoldsWithShape (bytecodeWords Guest.guestProgram) ∧
      ¬ ∃ execution, ∃ decoding : Decoding,
        extractor outcome.program outcome.input outcome.transcript outcome.proof = some execution ∧
        CostMachine.outputWithin guestWitnessDecoder guestWitnessDecoderSizeBound
          (guestWitnessDecoderBudget execution)
          (CostMachine.encodeGuestWitnessDecoderInput outcome.program execution) =
            some (CostMachine.encode decoding) ∧
        ExplainsStatement statement decoding] ≤
      knowledgeSoundnessBoundVcv Q

/-- **`AggregateSound` of the extractor a program computes is its VCVio form**: every adversary of
VCVio's is one of the statement's read in VCVio, its outcome the statement's with the transcript
read as the statement's. -/
theorem aggregateSound_iff_vcv (D P : LeanVM.CostMachine.Program) :
    AggregateSound D (extractorComputedBy P) ↔ AggregateSoundVcv D (extractorComputedByVcv P) := by
  classical
  refine ⟨fun h A Q hQ ↦ ?_, fun h A Q hQ ↦ ?_⟩
  · obtain ⟨A, rfl⟩ := Rpm.exists_toOracleComp A
    rw [← Rpm.queryCostAtMost_permutationCallCost_iff] at hQ
    have hR := h A Q hQ
    rw [knowledgeSoundnessBound_eq]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr hR))
    rw [Rpm.Pr_run, knowledgeSoundnessExperiment_eq, prEvent_map]
    exact prEvent_congr_of_support _ _ _ fun z _ ↦ by
      simp only [ExperimentOutcomeVcv.toOutcome, extractorComputedBy_transcriptOfVcv]
  · rw [Rpm.queryCostAtMost_permutationCallCost_iff] at hQ
    have hV := h _ Q hQ
    refine Rpm.Pr_run_le _ _ (knowledgeSoundnessBound_nonneg Q) ?_
    rw [knowledgeSoundnessExperiment_eq, prEvent_map, ← knowledgeSoundnessBound_eq]
    refine le_trans (le_of_eq ?_) hV
    exact prEvent_congr_of_support _ _ _ fun z _ ↦ by
      simp only [ExperimentOutcomeVcv.toOutcome, extractorComputedBy_transcriptOfVcv]

end LeanVM.Node

namespace LeanVM.Guest.Completeness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Node

/-- `guestCompletenessExperiment` in VCVio's model, run against VCVio's lazily sampled
permutation. -/
noncomputable def guestCompletenessExperimentVcv
    (adversary : OracleComp Common.RandomPermutationOracles GuestChoice) :
    ProbComp (GuestChoice × Bool) :=
  Common.runWithRandomPermutation do
    let c ← adversary
    let accepted ← proveAndVerify Common.queryPermutation guestProgram
      (PublicInput.ofDigest (statementDigest (deployedIv guestProgram) c.statement))
      (guestProve Common.queryPermutation guestProgram c.statement c.witness c.ρ (2 ^ 35))
    return (c, accepted)

open OracleComp OracleSpec in
/-- `GuestProverComplete` in VCVio's model. -/
def GuestProverCompleteVcv : Prop :=
  ∀ (adversary : OracleComp Common.RandomPermutationOracles GuestChoice) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let outcome ← guestCompletenessExperimentVcv adversary}[outcome.1.Valid ∧ outcome.2 = false] ≤
      completenessBoundVcv Q

/-- The statement's guest completeness experiment, read in VCVio and run, is VCVio's. -/
theorem guestCompletenessExperimentVcv_eq (B : Rpm.RpmComp GuestChoice) :
    Common.runWithRandomPermutation (Rpm.toOracleComp (guestCompletenessExperiment B)) =
      guestCompletenessExperimentVcv (Rpm.toOracleComp B) := by
  rw [guestCompletenessExperimentVcv]
  refine congrArg Common.runWithRandomPermutation ?_
  rw [guestCompletenessExperiment, Rpm.toOracleComp_bind]
  refine bind_congr fun c ↦ ?_
  simp only [Rpm.toOracleComp_bind, toOracleComp_proveAndVerify, toOracleComp_guestProve,
    Rpm.toOracleComp_pure]

/-- **`GuestProverComplete` is its VCVio form.** -/
theorem guestProverComplete_iff_vcv : GuestProverComplete ↔ GuestProverCompleteVcv := by
  classical
  refine ⟨fun h B Q hB ↦ ?_, fun h B Q hB ↦ ?_⟩
  · obtain ⟨B, rfl⟩ := Rpm.exists_toOracleComp B
    rw [← Rpm.queryCostAtMost_permutationCallCost_iff] at hB
    rw [← guestCompletenessExperimentVcv_eq, ← Rpm.Pr_run, completenessBound_eq]
    exact ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (h B Q hB))
  · rw [Rpm.queryCostAtMost_permutationCallCost_iff] at hB
    refine Rpm.Pr_run_le _ _ (completenessBound_nonneg Q) ?_
    rw [guestCompletenessExperimentVcv_eq, ← completenessBound_eq]
    exact h _ Q hB

end LeanVM.Guest.Completeness

/-- **The corollaries in VCVio's model**: `Statement.Corollaries` holds exactly when their VCVio
forms do. -/
theorem LeanVM.corollaries_iff_vcv (PE PD : LeanVM.CostMachine.Program) :
    Statement.Corollaries PE PD ↔
      LeanVM.Node.AggregateSoundVcv PD (LeanVM.extractorComputedByVcv PE) ∧
        LeanVM.Guest.Completeness.GuestProverCompleteVcv :=
  ⟨fun h ↦ ⟨(LeanVM.Node.aggregateSound_iff_vcv PD PE).1 h.aggregateSound,
      LeanVM.Guest.Completeness.guestProverComplete_iff_vcv.1 h.guestProverComplete⟩,
    fun h ↦ ⟨(LeanVM.Node.aggregateSound_iff_vcv PD PE).2 h.1,
      LeanVM.Guest.Completeness.guestProverComplete_iff_vcv.2 h.2⟩⟩

end
