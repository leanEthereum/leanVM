module

public import LeanVM.Protocol.LeanVM
public import LeanVM.Protocol.LeanVMRpm
public import LeanVM.Guest.Batch.Children
public import LeanVM.Guest.Batch.Rpm
public import LeanVM.Guest.Batch.Transcript
public import LeanVM.Guest.EndRpm
public import LeanVM.Guest.Budget.Closed
public import LeanVM.Prover.End
public import LeanVM.Prover.EndChild
public import LeanVM.Protocol.Verifier.Defers
public import LeanVM.Prover.ExecuteSound
public import LeanVM.Prover.ExecuteComplete
public import LeanVM.Prover.ExecuteCompleteX
public import LeanVM.Guest.HonestChildren
public import LeanVM.Guest.EndExecHonest
public import LeanVM.Guest.EndExecFinal
public import XmssSecurity.Rpm
public import Sphincs.Security
public import LeanDa.End
public import Statement.Theorems
public import Statement.Corollaries
public import LeanVM.Corollaries
public import LeanVM.Protocol.WithHash
public import LeanVM.Guest.WithHash
public import LeanVM.Cost.KnowledgeExtractor
public import LeanVM.Machine.DecoderSize
public import LeanVM.Machine.Injective
public import LeanVM.Guest.DecoderProgram
public import LeanVM.Cost.DecoderSpec
public import LeanVM.Cost.Bounds.Guest.Budget
public import LeanVM.Cost.GuestDecoding
public import LeanVM.Wire.OneEncoding
public import LeanVM.Wire.Honest
public import LeanVM.Guest.CoreMode.HeapLocSound
public import LeanVM.Guest.CoreMode.HeapLocLoop

public section

/-! # The end theorems of leanVM

`LeanVM.theorems_hold` proves `Statement.Theorems` (`statement.tex`, `Statement/Theorems.lean`) at
the compiled extractor and decoder programs, and `LeanVM.corollaries_hold` proves
`Statement.Corollaries` from it (`LeanVM.corollaries_of_theorems`, `LeanVM/Corollaries.lean`). The
build pins their axioms; CI's axiom check (`tools/axiom-footprint.sh`, `check-all.sh`) also checks
every `lean_vm` theorem `statement.tex` cites. -/

/-- **Every end theorem**, `Statement/Theorems.lean`: the extractor
`LeanVM.Machine.knowledgeExtractorProgram` (`Cost/KnowledgeExtractor.lean`), and the decoder
`LeanVM.Machine.guestWitnessDecoderProgram`, which computes `LeanVM.Guest.End.decode` within its size
bound and budget (`Cost/DecoderSpec.lean`, `Cost/Bounds/Guest/Budget.lean`): the compiled
programs, translated to the statement's machine (`Machine.translate`, `Machine.simulate`). -/
theorem LeanVM.theorems_hold :
    Statement.Theorems (leanVmKnowledgeExtractor := LeanVM.Machine.knowledgeExtractorProgram)
      (guestWitnessDecoder := LeanVM.Machine.guestWitnessDecoderProgram) where
  leanVmKnowledgeSoundness := by
    rw [LeanVM.Machine.extractorOf_knowledgeExtractorProgram]
    exact LeanVM.knowledgeSoundness_holds
  leanVmCompleteness := LeanVM.completeness_holds
  guestKnowledgeSoundness := LeanVM.Guest.End.guestKnowledge_of_decode
    (LeanVM.Cost.decoderProgram_spec LeanVM.Cost.Bounds.Guest.decoderPriceWithinBudget)
    LeanVM.Machine.decoderProgram_supported LeanVM.Machine.guestWitnessDecoderProgram_size_le
  statementDigestBinds := LeanVM.Guest.Binding.digest_binds
  guestExecutionComplete := LeanVM.Guest.EndExec.guestExecution_complete_holds
  batchingSound := LeanVM.Guest.Batch.batch_sound_holds
  leanXmssStronglyUnforgeable := XmssSecurity.leanXmss_rpm_security
  leanSphincsStronglyUnforgeable := Sphincs.leanSphincsStronglyUnforgeable
  leanDaComplete := LeanDa.leanDa_complete
  leanDaPositionBinding := LeanDa.leanDa_positionBinding_rpm
  leanDaMembershipSound := LeanDa.leanDa_membershipSound_rpm

/-- info: 'LeanVM.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.theorems_hold

/-- **Every corollary**, `Statement/Corollaries.lean`, for the compiled extractor and decoder
programs. -/
theorem LeanVM.corollaries_hold :
    Statement.Corollaries (leanVmKnowledgeExtractor := LeanVM.Machine.knowledgeExtractorProgram)
      (guestWitnessDecoder := LeanVM.Machine.guestWitnessDecoderProgram) :=
  LeanVM.corollaries_of_theorems LeanVM.theorems_hold

/-- info: 'LeanVM.corollaries_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.corollaries_hold

end
