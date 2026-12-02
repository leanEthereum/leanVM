module

public import LeanVM.Ram.End.Extractor
public import LeanVM.Ram.End.Decoder
public import LeanVM.Prover.EndChild
public import LeanVM.Protocol.EndToEnd.Complete.Rpm
public import LeanVM.Guest.Binding
public import LeanVM.Guest.EndExecFinal
public import LeanVM.Guest.Batch.End
public import LeanVM.Protocol.ExperimentRpm
public import XmssSecurity.Rpm
public import Sphincs.Security
public import LeanDa.End
public import LeanDa.EndRpm
public import Statement.Theorems
public import Common.RandomPermutation

/-!
# The end theorems at the compiled programs

`theorems_hold_of`: `Statement.Theorems` at the compiled extractor and decoder, `compile PE` and
`compile PD`, from their facts (`ExtractorFacts`, `DecoderFacts` for `decode`) and the stack's
(`StackFacts`); leanVM's and the batching's experiments from their VCVio forms
(`Protocol/ExperimentRpm.lean`, `Guest/Batch/End.lean`). `LeanVM.theorems_hold` is this at the compiled programs.
-/

namespace LeanVM.Ram.End

open LeanVM.Ram.Lang (MachineProgram)

/-- **Every end theorem** at the compiled extractor `PE` and decoder `PD`, from their facts. -/
public theorem theorems_hold_of {PE PD : MachineProgram} (FE : ExtractorFacts PE)
    (hS : StackFacts) (FD : DecoderFacts PD fun t ↦ Guest.End.decode t.memory) :
    Statement.Theorems (leanVmKnowledgeExtractor := compile PE)
      (guestWitnessDecoder := compile PD) where
  leanVmKnowledgeSoundness :=
    LeanVM.knowledgeSoundness_extractorComputedBy (knowledgeSoundness_of_facts FE hS)
  leanVmCompleteness := LeanVM.completeness_of_vcv LeanVM.completeness_holds
  guestKnowledgeSoundness := guestKnowledge_of_decode FD
  statementDigestBinds := LeanVM.Guest.Binding.digest_binds
  guestExecutionComplete := LeanVM.Guest.EndExec.guestExecution_complete_holds
  batchingSound := LeanVM.Guest.Batch.batchingSound_holds
  leanXmssStronglyUnforgeable := XmssSecurity.leanXmss_rpm_security
  leanSphincsStronglyUnforgeable := Sphincs.leanSphincsStronglyUnforgeable
  leanDaComplete := LeanDa.leanDa_complete
  leanDaPositionBinding := LeanDa.leanDa_positionBinding_rpm
  leanDaMembershipSound := LeanDa.leanDa_membershipSound_rpm

/--
info: 'LeanVM.Ram.End.theorems_hold_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms theorems_hold_of

end LeanVM.Ram.End
