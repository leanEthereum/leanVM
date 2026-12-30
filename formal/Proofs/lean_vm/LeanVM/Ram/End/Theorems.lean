module

public import LeanVM.Ram.End.Extractor
public import LeanVM.Ram.End.Decoder
public import LeanVM.Guest.Batch.Vcv
public import Security.Theorems
import LeanVM.Ram.End.DecoderObligations
import LeanVM.Protocol.EndToEnd.Complete.Rpm
import LeanVM.Guest.Binding
import LeanVM.Guest.ExecBackendGuest
import LeanVM.Guest.Batch.End
import LeanVM.Protocol.ExperimentRpm
public import LeanVM.Aggregate.Experiment
import LeanVM.Aggregate.Complete
public import LeanVM.Aggregate.SoundnessVcv
import LeanVM.Aggregate.Soundness

/-!
# The end theorems at the compiled programs

`theorems_hold_of`: `Security.Theorems` at the compiled extractor and decoder, `compile PE` and
`compile PD`, from their facts (`ExtractorFacts`, `DecoderFacts` for `decode`, whose obligations
hold: `decoderObligations_hold`) and the stack's (`StackFacts`), `aggregateKnowledgeSoundness` from
three of the others (`Aggregate/Soundness.lean`), the end statements of the random-permutation model
from their VCVio forms (`Protocol/ExperimentRpm.lean`, `Guest/Batch/End.lean`,
`Aggregate/Experiment.lean`), and `aggregate`'s completeness from the others
(`Aggregate/Complete.lean`).
The checks of the guest's placed functions
(`GuestChecks`) are an instance argument here, so that no module below `LeanVM/Checked.lean` imports the generated ones.
`LeanVM.theorems_hold` is this at the compiled programs and at the checks' instance. `LeanVM.theorems_iff_vcv`:
`Security.Theorems` is equivalent to the end statements in VCVio's model.
-/

namespace LeanVM.Ram.End

open LeanVM.Ram.Lang (MachineProgram)

set_option linter.concreteInstances false

variable [Guest.Compiled.Cpl.GuestChecks]

/-- **Every end theorem** at the compiled extractor `PE` and decoder `PD`, from their facts. -/
public theorem theorems_hold_of {PE PD : MachineProgram} (FE : ExtractorFacts PE)
    (hS : StackFacts) (FD : DecoderFacts PD fun t ↦ Guest.End.decode t.memory) :
    Security.Theorems (leanVmKnowledgeExtractor := compile PE)
      (guestWitnessDecoder := compile PD) :=
  have hK := LeanVM.knowledgeSoundness_extractorComputedBy (knowledgeSoundness_of_facts FE hS)
  have hG := guestKnowledge_of_decode decoderObligations_hold FD
  { leanVmKnowledgeSoundness := hK
    leanVmCompleteness := LeanVM.completeness_of_vcv LeanVM.completeness_holds_vcv
    guestKnowledgeSoundness := hG
    guestCompleteness := LeanVM.Guest.EndExec.guestExecution_complete_holds
    statementDigestBinds := LeanVM.Guest.Binding.digest_binds
    batchingSound := LeanVM.Guest.Batch.batchingSound_holds
    aggregateKnowledgeSoundness :=
      LeanVM.Aggregate.aggregateKnowledgeSoundness_of hK hG LeanVM.Guest.Binding.digest_binds
    aggregateCompleteness := LeanVM.Aggregate.aggregateCompleteness_holds }

/--
info: 'LeanVM.Ram.End.theorems_hold_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms theorems_hold_of

end LeanVM.Ram.End

namespace LeanVM

/-- **The end theorems in VCVio's model**: `Security.Theorems` holds exactly when its statements
of the random-permutation model, each read over VCVio's oracle computations with its bound in
`ℝ≥0∞` (`*Vcv`), and its other statements do. This bridges the probability model only: the other
statements, and the fields and helpers all of them are written with, are the statement's own,
bridged to the libraries by the ring isomorphisms and lemmas `formal/AGENTS.md` lists. -/
public theorem theorems_iff_vcv (PE PD : CostMachine.Program) :
    Security.Theorems PE PD ↔
      (LeanVM.KnowledgeSoundnessVcv (LeanVM.extractorComputedByVcv PE) ∧ LeanVM.CompletenessVcv ∧
        LeanVM.Node.GuestKnowledgeSoundness PD ∧ LeanVM.Guest.Completeness.GuestCompleteness ∧
        LeanVM.Node.StatementDigestBinds ∧ LeanVM.Guest.Batch.BatchingSoundVcv ∧
        LeanVM.Aggregate.AggregateKnowledgeSoundnessVcv PD (LeanVM.extractorComputedByVcv PE) ∧
        LeanVM.Aggregate.AggregateCompletenessVcv) := by
  constructor
  · intro h
    exact ⟨(LeanVM.knowledgeSoundness_extractorComputedBy_iff_vcv PE).1
        h.leanVmKnowledgeSoundness,
      LeanVM.completeness_iff_vcv.1 h.leanVmCompleteness, h.guestKnowledgeSoundness,
      h.guestCompleteness, h.statementDigestBinds,
      LeanVM.Guest.Batch.batchingSound_iff_vcv.1 h.batchingSound,
      (LeanVM.Aggregate.aggregateKnowledgeSoundness_iff_vcv PD PE).1
        h.aggregateKnowledgeSoundness,
      LeanVM.Aggregate.aggregateCompleteness_iff_vcv.1 h.aggregateCompleteness⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨(LeanVM.knowledgeSoundness_extractorComputedBy_iff_vcv PE).2 h1,
      LeanVM.completeness_iff_vcv.2 h2, h3, h4, h5, LeanVM.Guest.Batch.batchingSound_iff_vcv.2 h6,
      (LeanVM.Aggregate.aggregateKnowledgeSoundness_iff_vcv PD PE).2 h7,
      LeanVM.Aggregate.aggregateCompleteness_iff_vcv.2 h8⟩

/--
info: 'LeanVM.theorems_iff_vcv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms theorems_iff_vcv

end LeanVM
