module

public import LeanVM.Protocol.LeanVM
public import LeanVM.Protocol.LeanVMRpm
public import LeanVM.Guest.Batch.Children
public import LeanVM.Guest.Batch.Rpm
public import LeanVM.Guest.Batch.Transcript
public import LeanVM.Guest.Batch.End
public import LeanVM.Protocol.ExperimentRpm
public import LeanVM.Prover.EndChild
public import LeanVM.Protocol.Verifier.Defers
public import LeanVM.Prover.ExecuteSound
public import LeanVM.Prover.ExecuteComplete
public import LeanVM.Prover.ExecuteCompleteX
public import LeanVM.Guest.HonestChildren
public import LeanVM.Guest.EndExecHonest
public import LeanVM.Guest.EndExecFinal
public import Security.Theorems
public import Security.Corollaries
public import LeanVM.Corollaries
public import LeanVM.Protocol.WithHash
public import LeanVM.Guest.WithHash
public import LeanVM.Ram.End.ExtractorFacts
public import LeanVM.Ram.End.DecoderFacts
public import LeanVM.Ram.End.DecoderObligations
public import LeanVM.Ram.End.Theorems
public import LeanVM.Guest.CoreMode.HeapLocSound
public import LeanVM.Guest.CoreMode.HeapLocLoop
public import LeanVM.Guest.B1.Whir.CHonNamed
public import LeanVM.Pcs.Sound.Main
public import LeanVM.Pcs.Complete.Theorem
public import LeanVM.Pcs.Complete.ZkTheorem
public import LeanVM.Pcs.Zk.Main

public section

/-! # The end theorems of leanVM and of leanPCS

`LeanVM.theorems_hold` proves `Security.Theorems` (`Security/Theorems.lean`) at
the compiled extractor and decoder programs, and `LeanVM.corollaries_hold` proves
`Security.Corollaries` from it (`LeanVM.corollaries_of_theorems`, `LeanVM/Corollaries.lean`);
`LeanVM.theorems_iff_vcv` and `LeanVM.corollaries_iff_vcv` state both equivalent to their
forms in VCVio's model. `LeanPcs.theorems_hold` proves `Security.LeanPcsTheorems` at leanPCS's
commitment extractor and simulator (`LeanVM/Pcs/`). The build pins their axioms (here, and
`theorems_iff_vcv`'s in `Ram/End/Theorems.lean`); CI's axiom check (`tools/axiom-footprint.sh`,
`check-all.sh`) also checks the `lean_vm` theorems `axiom-pins.txt` lists. -/

/-- **Every end theorem**, `Security/Theorems.lean`, at the compiled extractor
`LeanVM.CostMachine.knowledgeExtractorProgram` and decoder `LeanVM.CostMachine.guestWitnessDecoderProgram`,
programs of the statement's machine (`Ram.compile`): from their facts
(`Ram/End/ExtractorFacts.lean`, `Ram/End/DecoderFacts.lean`, the decoder's obligations
`Ram/End/DecoderObligations.lean`) by `Ram.End.theorems_hold_of`. -/
theorem LeanVM.theorems_hold :
    Security.Theorems (leanVmKnowledgeExtractor := LeanVM.CostMachine.knowledgeExtractorProgram)
      (guestWitnessDecoder := LeanVM.CostMachine.guestWitnessDecoderProgram) :=
  LeanVM.Ram.End.theorems_hold_of LeanVM.Ram.End.extractorFacts LeanVM.Ram.End.stackFacts
    (LeanVM.Ram.End.decoderFacts LeanVM.Ram.End.decoderObligations_hold)

/-- info: 'LeanVM.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.theorems_hold

/-- **Every corollary**, `Security/Corollaries.lean`, for the compiled extractor and decoder
programs. -/
theorem LeanVM.corollaries_hold :
    Security.Corollaries (leanVmKnowledgeExtractor := LeanVM.CostMachine.knowledgeExtractorProgram)
      (guestWitnessDecoder := LeanVM.CostMachine.guestWitnessDecoderProgram) :=
  LeanVM.corollaries_of_theorems LeanVM.theorems_hold

/-- info: 'LeanVM.corollaries_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.corollaries_hold

/--
info: 'LeanVM.corollaries_iff_vcv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanVM.corollaries_iff_vcv

/-- **Every end theorem of leanPCS**, `Security/Theorems.lean`, at the commitment extractor
`LeanPcs.pcsExtractor` (`Pcs/Sound/PcsExtractor.lean`) and the simulator `LeanPcs.Zk.zkSimulator`
(`Pcs/Zk/Simulator.lean`), two Lean functions: extraction (`Pcs/Sound/Main.lean`), completeness
(`Pcs/Complete/Theorem.lean`), completeness in the zero-knowledge layout
(`Pcs/Complete/ZkTheorem.lean`) and zero knowledge (`Pcs/Zk/Main.lean`). -/
theorem LeanPcs.theorems_hold :
    Security.LeanPcsTheorems LeanPcs.pcsExtractor LeanPcs.Zk.zkSimulator where
  extraction := LeanPcs.extraction_holds
  completeness := LeanPcs.Complete.completeness_holds
  zkCompleteness := LeanPcs.Complete.zkCompleteness_holds
  zeroKnowledge := LeanPcs.Zk.zeroKnowledge_holds

/-- info: 'LeanPcs.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanPcs.theorems_hold

end
