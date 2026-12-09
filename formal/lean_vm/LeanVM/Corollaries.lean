module

public import Statement.Theorems
public import Statement.Corollaries
public import LeanVM.Protocol.ExperimentRpm
public import LeanVM.CorollariesVcv
import LeanVM.Guest.Batch.Node
import LeanVM.Protocol.EndToEnd.Complete.Fixed

public section

open OracleComp OracleSpec

namespace LeanVM.Guest.Completeness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node

/-- The execution the guest's prover proves on a choice: `guestExecution`'s, or any where the
executor stops. -/
def GuestChoice.execution (c : GuestChoice) : Execution guestProgram :=
  (guestExecution guestProgram c.statement c.witness).toOption.getD ⟨0, fun _ ↦ 0, 0, []⟩

/-- The completeness choice of a guest choice: the guest program on the statement's digest, at
the choice's execution and rate. -/
def GuestChoice.toChoice (c : GuestChoice) : CompletenessChoice :=
  ⟨guestProgram, PublicInput.ofDigest (statementDigest (deployedIv guestProgram) c.statement),
    c.execution, c.ρ⟩

/-- **A guest choice in scope is a completeness choice in scope, its prover the honest one**: the
executor's run is a valid execution within the cap (`GuestExecutionComplete`), which `guestProve`
proves with the honest prover. -/
theorem GuestChoice.toChoice_valid (hE : GuestExecutionComplete) {c : GuestChoice} (hc : c.Valid) :
    c.toChoice.Valid ∧
      guestProve Common.queryPermutation guestProgram c.statement c.witness c.ρ (2 ^ 35) =
        Prover.prove Common.queryPermutation c.toChoice.program c.toChoice.input
          c.toChoice.execution c.toChoice.ρ (2 ^ 35) := by
  obtain ⟨hrel, hlim, hρ1, hρ4⟩ := hc
  obtain ⟨t, he, hv, hkx, hsz⟩ := hE c.statement c.witness hrel hlim
  have hx : c.execution = t := by
    rw [GuestChoice.execution, he]
    rfl
  rw [GuestChoice.toChoice, hx]
  exact ⟨⟨hv, hkx, hsz, hρ1, hρ4⟩, by rw [guestProve, he]⟩

/-- **`GuestProverCompleteVcv`** from `CompletenessVcv` at the adversary's choices mapped to
completeness choices (`completeness_of_choice`: on a choice in scope the guest's prover proves the
execution the executor returns with the honest prover). -/
theorem guestProverCompleteVcv_of (hC : CompletenessVcv) (hE : GuestExecutionComplete) :
    GuestProverCompleteVcv := fun _ _ hB ↦
  LeanVM.completeness_of_choice hC hB GuestChoice.toChoice
    (fun c ↦ guestProve Common.queryPermutation guestProgram c.statement c.witness c.ρ (2 ^ 35))
    GuestChoice.Valid fun _ hc ↦ GuestChoice.toChoice_valid hE hc

/-- The guest's prover over the statement's `π`, read in VCVio, is the one over VCVio's. -/
theorem toOracleComp_guestProve (guest : LeanIsaProgram) (s : NodeStatement) (w : NodeWitness)
    (ρ fuel : ℕ) :
    Rpm.toOracleComp (guestProve Rpm.queryPermutation guest s w ρ fuel) =
      guestProve Common.queryPermutation guest s w ρ fuel := by
  unfold guestProve
  generalize guestExecution guest s w = r
  cases r with
  | ok t => exact toOracleComp_prove _ _ _ _ _
  | error _ => rfl

/-- The statement's guest completeness experiment, read in VCVio and run, is VCVio's. -/
theorem guestCompletenessExperimentVcv_eq (B : Rpm.Comp GuestChoice) :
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
  rw [GuestProverCompleteVcv, ← Rpm.forall_toOracleComp]
  refine forall_congr' fun B ↦ forall_congr' fun Q ↦ ?_
  rw [Rpm.queryCostAtMost_permutationCallCost_iff,
    Rpm.Pr_run_le_iff _ _ (completenessBound_nonneg Q), guestCompletenessExperimentVcv_eq,
    ← completenessBound_eq]

end LeanVM.Guest.Completeness

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- **`AggregateSound` of the extractor a program computes is its VCVio form**: every adversary of
VCVio's is one of the statement's read in VCVio, its outcome the statement's with the transcript
read as the statement's. -/
theorem aggregateSound_iff_vcv (D P : LeanVM.CostMachine.Program) :
    AggregateSound D (extractorComputedBy P) ↔ AggregateSoundVcv D (extractorComputedByVcv P) := by
  rw [AggregateSoundVcv, ← Rpm.forall_toOracleComp]
  refine forall_congr' fun A ↦ forall_congr' fun Q ↦ ?_
  rw [Rpm.queryCostAtMost_permutationCallCost_iff,
    Rpm.Pr_run_le_iff _ _ (knowledgeSoundnessBound_nonneg Q), knowledgeSoundnessExperiment_eq,
    prEvent_map, ← knowledgeSoundnessBound_eq]
  simp only [ExperimentOutcomeVcv.toOutcome, extractorComputedBy_transcriptOfVcv]

end LeanVM.Node

open LeanVM.Guest LeanVM.Guest.Completeness in
/-- **The corollaries follow from the end theorems**, field by field: `aggregateSound` from
`leanVmKnowledgeSoundness`, `guestKnowledgeSoundness` and `statementDigestBinds` (an accepted proof
whose extracted execution decodes, by `guestKnowledgeSoundness`, to a statement of the accepted
digest, which `statementDigestBinds` identifies with the accepted statement or turns into a
collision: the event is within `leanVmKnowledgeSoundness`'s); `guestProverComplete` from
`guestExecutionComplete` and `leanVmCompleteness` in VCVio (`guestProverCompleteVcv_of`). -/
theorem LeanVM.corollaries_of_theorems {extractorProgram decoderProgram : LeanVM.CostMachine.Program}
    (h : Statement.Theorems (leanVmKnowledgeExtractor := extractorProgram)
      (guestWitnessDecoder := decoderProgram)) :
    Statement.Corollaries (leanVmKnowledgeExtractor := extractorProgram)
      (guestWitnessDecoder := decoderProgram) where
  aggregateSound := by
    intro A Q hA
    refine le_trans (Rpm.Pr_mono _ ?_) (h.leanVmKnowledgeSoundness A Q hA)
    rintro ⟨prog, input, π, b, T⟩ ⟨s, hb, hprog, hpub, -, hno⟩
    dsimp only at hprog
    subst hprog
    refine ⟨hb, ?_⟩
    rintro ⟨t, hx, hv⟩
    obtain ⟨d, hdec, hd, hrel⟩ := h.guestKnowledgeSoundness input t hv
    refine hno ⟨t, d, hx, hdec, ?_⟩
    rcases h.statementDigestBinds _ _ _ _ (hd.trans hpub) with ⟨h1, h2⟩ | hc
    · exact Or.inl ⟨h1, h2, h1 ▸ h2 ▸ hrel⟩
    · exact Or.inr hc
  guestProverComplete := guestProverComplete_iff_vcv.2
    (guestProverCompleteVcv_of (completeness_iff_vcv.1 h.leanVmCompleteness)
      h.guestExecutionComplete)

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
