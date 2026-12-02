module

public import Zkvm
public import Guest.Batch.Children
public import Guest.Batch.Rpm
public import Guest.Batch.Transcript
public import Guest.EndRpm
public import Guest.CompletenessBounds.Closed
public import Guest.Prover.EndChild
public import Guest.FreshClaim
public import Guest.Binding
public import Guest.EndExecHonest
public import Guest.EndExecFinal
public import Guest.Statement.Theorems
public import Guest.Statement.Corollaries
public import Guest.Corollaries
public import Guest.WithHash
public import Guest.Cost.End.Decoder
public import Guest.Cost.End.DecoderFacts
public import Guest.Cost.Lang.Flat.Parse
public import Guest.CoreMode.HeapLocSound
public import Guest.CoreMode.HeapLocLoop

public section

/-! # The end theorems of the guest program

`Guest.theorems_hold` proves `Guest.Statement.Theorems` (`Guest/Statement/Theorems.lean`) at the
compiled decoder program, and `Guest.corollaries_hold` proves `Guest.Statement.Corollaries` from
it and leanVM's end theorems (`Zkvm.theorems_hold`, `zkvm/Zkvm.lean`) by
`Guest.corollaries_of_theorems` (`Guest/Corollaries.lean`). The build pins their axioms; CI's
axiom check (`tools/axiom-footprint.sh`, `check-all.sh`) also checks the theorems `axiom-pins.txt`
lists. -/

/-- **The guest's end theorems** at the compiled decoder `PD`, from its facts (`DecoderFacts`, for
the proofs' decoder `LeanVM.Guest.End.decode`). -/
theorem Guest.theorems_hold_of {PD : LeanVM.Ram.Lang.MachineProgram}
    (FD : LeanVM.Ram.End.DecoderFacts PD fun t ↦ LeanVM.Guest.End.decode t.memory) :
    Guest.Statement.Theorems (guestWitnessDecoder := LeanVM.Ram.compile PD) where
  guestKnowledgeSoundness := LeanVM.Ram.End.guestKnowledge_of_decode FD
  statementDigestBinds := LeanVM.Guest.Binding.digest_binds
  guestExecutionComplete := LeanVM.Guest.EndExec.guestExecution_complete_holds
  batchingSound := LeanVM.Guest.Batch.batch_sound_holds

/-- info: 'Guest.theorems_hold_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Guest.theorems_hold_of

/-- **The guest's end theorems**, `Guest/Statement/Theorems.lean`, at the compiled decoder
`LeanVM.CostMachine.guestWitnessDecoderProgram`, a program of the statement's machine
(`Ram.compile`): from its facts (`Cost/End/DecoderFacts.lean`) by `Guest.theorems_hold_of`. -/
theorem Guest.theorems_hold :
    Guest.Statement.Theorems
      (guestWitnessDecoder := LeanVM.CostMachine.guestWitnessDecoderProgram) :=
  Guest.theorems_hold_of LeanVM.Ram.End.decoderFacts

/-- info: 'Guest.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Guest.theorems_hold

/-- **Every corollary**, `Guest/Statement/Corollaries.lean`, for the compiled extractor and decoder
programs: from `Zkvm.theorems_hold` and `Guest.theorems_hold`. -/
theorem Guest.corollaries_hold :
    Guest.Statement.Corollaries
      (leanVmKnowledgeExtractor := LeanVM.CostMachine.knowledgeExtractorProgram)
      (guestWitnessDecoder := LeanVM.CostMachine.guestWitnessDecoderProgram) :=
  Guest.corollaries_of_theorems Zkvm.theorems_hold Guest.theorems_hold

/-- info: 'Guest.corollaries_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Guest.corollaries_hold

end
