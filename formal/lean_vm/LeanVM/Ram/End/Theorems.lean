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
`theorems_iff_vcv`: `Statement.Theorems` is equivalent to the end statements in VCVio's model.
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

/-- **The end theorems in VCVio's model**: `Statement.Theorems` holds exactly when the end
statements written over VCVio's oracle computations, with their bounds in `ℝ≥0∞` (`*Vcv`, `*VCVio`),
do. Each statement of the random-permutation model is equivalent to its VCVio form: every
adversary of VCVio's is one of the statement's read in VCVio (`Rpm.exists_toOracleComp`), with the
same query costs, the same probabilities and the same bounds. The others are unchanged. -/
public theorem theorems_iff_vcv (PE PD : CostMachine.Program) :
    Statement.Theorems PE PD ↔
      (LeanVM.KnowledgeSoundnessVcv (LeanVM.extractorComputedByVcv PE) ∧ LeanVM.CompletenessVcv ∧
        LeanVM.Node.GuestKnowledgeSoundness PD ∧ LeanVM.Node.StatementDigestBinds ∧
        LeanVM.Guest.Completeness.GuestExecutionComplete ∧ LeanVM.Guest.Batch.BatchingSoundVcv ∧
        LeanXmss.RandomPermutationModel.LeanXmssStronglyUnforgeableVcv ∧
        Sphincs.LeanSphincsStronglyUnforgeableVcv ∧ LeanDa.LeanDaComplete ∧
        LeanDa.LeanDaPositionBindingVCVio ∧ LeanDa.LeanDaMembershipSoundVCVio) := by
  constructor
  · intro h
    exact ⟨(LeanVM.knowledgeSoundness_extractorComputedBy_iff PE).1 h.leanVmKnowledgeSoundness,
      LeanVM.completeness_iff_vcv.1 h.leanVmCompleteness, h.guestKnowledgeSoundness,
      h.statementDigestBinds, h.guestExecutionComplete,
      LeanVM.Guest.Batch.batchingSound_iff_vcv.1 h.batchingSound,
      XmssSecurity.leanXmssStronglyUnforgeable_iff_vcv.1 h.leanXmssStronglyUnforgeable,
      Sphincs.leanSphincsStronglyUnforgeable_iff_vcv.1 h.leanSphincsStronglyUnforgeable,
      h.leanDaComplete, LeanDa.leanDaPositionBinding_iff_vcvio.1 h.leanDaPositionBinding,
      LeanDa.leanDaMembershipSound_iff_vcvio.1 h.leanDaMembershipSound⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨(LeanVM.knowledgeSoundness_extractorComputedBy_iff PE).2 h1,
      LeanVM.completeness_iff_vcv.2 h2, h3, h4, h5, LeanVM.Guest.Batch.batchingSound_iff_vcv.2 h6,
      XmssSecurity.leanXmssStronglyUnforgeable_iff_vcv.2 h7,
      Sphincs.leanSphincsStronglyUnforgeable_iff_vcv.2 h8, h9,
      LeanDa.leanDaPositionBinding_iff_vcvio.2 h10, LeanDa.leanDaMembershipSound_iff_vcvio.2 h11⟩

/--
info: 'LeanVM.Ram.End.theorems_iff_vcv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms theorems_iff_vcv

end LeanVM.Ram.End
