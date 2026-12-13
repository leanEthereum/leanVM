module

public import Zkvm
public import Executable
public import Guest.Batch.Children
public import Guest.Batch.Rpm
public import Guest.Batch.Transcript
public import Guest.EndFinal
public import Guest.Batch.End
public import Guest.FreshClaim
public import Guest.Binding
public import Guest.Child.Agree
public import Guest.EndExecHonest
public import Guest.EndExecFinal
public import Guest.Statement.Theorems
public import Guest.Statement.Corollaries
public import Guest.WithHash
public import Guest.Corollaries
public import Guest.Cost.End.DecoderFacts
public import Guest.Cost.End.DecoderObligations
public import Guest.Cost.Lang.Flat.Parse
public import Guest.CoreMode.HeapLocSound
public import Guest.CoreMode.HeapLocLoop

public section

/-! # The end theorems of the guest program

`Guest.theorems_hold` (at the end) proves `Guest.Statement.Theorems`
(`Guest/Statement/Theorems.lean`), the guest program's end statements, for the compiled
decoder program `LeanVM.CostMachine.guestWitnessDecoderProgram`. `Guest.corollaries_of_theorems`
(`Guest/Corollaries.lean`) proves `Guest.Statement.Corollaries` (`Guest/Statement/Corollaries.lean`)
from the fields of leanVM's end theorems (`Zkvm.Statement.Theorems`, proved in `leanvm/Proofs/zkvm/Zkvm.lean`),
of the executable prover's (`Executable.Statement.Theorems`, proved in `leanvm/Proofs/executable/Executable.lean`)
and of the guest's alone, and `Guest.corollaries_hold` for the compiled extractor and decoder
programs (`LeanVM.CostMachine.knowledgeExtractorProgram`,
`LeanVM.CostMachine.guestWitnessDecoderProgram`), from `Zkvm.theorems_hold`,
`Executable.theorems_hold` and `Guest.theorems_hold`.

**The guest decoder.** `Guest.Statement.Theorems` takes the guest program's decoder as a program of
the cost machine (`GuestKnowledgeSoundness`, `Guest/Statement/LeanVmGuest.lean`):
`LeanVM.CostMachine.guestWitnessDecoderProgram`, the proofs' decoder `LeanVM.Guest.End.decode`
written for the compiler (`Guest/Cost/Decoder/`), compiled to the machine (`Ram.compile`,
`Cost/Compile.lean`), within `Cost.Machine.maxProgramSize` (`Guest/Cost/End/DecoderSize.lean`) and
computing `decode` on every valid execution within leanVM's limits within its budget, the
decoder's obligations holding (`Guest/Cost/End/DecoderFacts.lean`: `decoderFacts`, its price `Guest/Cost/Price/Decoder/`).
`theorems_hold` and `corollaries_hold` take no hypothesis (the `example` after `theorems_hold` pins
the statement). Its fields are proved by `theorems_hold_of`, for any decoder program with the facts
its compilation must provide for `decode` (`DecoderFacts`), whose decodings explain the input by
`guest_knowledge`.

Each theorem below proves a proposition of `Statement/`, except the memory-decoder form
`MemoryGuestKnowledge`, `guest`'s own definition (`Guest/EndFinal.lean`), a step to `Statement`'s
`GuestKnowledgeSoundness`; the final `example`, after `theorems_hold`, checks the end theorem
against `Guest.Statement.Theorems` itself:

* `LeanVM.Guest.End.guest_knowledge : DecoderObligations → MemoryGuestKnowledge decode` (`guest`'s
  definition, its obligations `LeanVM.Ram.End.decoderObligations_hold`,
  `Guest/Cost/End/DecoderObligations.lean`) and `LeanVM.Guest.Binding.digest_binds :
  StatementDigestBinds` (`Guest/Statement/LeanVmGuest.lean`): the leanISA guest program, its
  witness named by the decoder of memories `LeanVM.Guest.End.decode` (`Guest/EndDecode.lean`);
  `GuestKnowledgeSoundness D` of `Guest/Statement/LeanVmGuest.lean` follows for a decoder program
  `D` that computes it within its size bound and budget (`LeanVM.Ram.End.guestKnowledge_of_decode`),
  the compiled `LeanVM.CostMachine.guestWitnessDecoderProgram`;
* `LeanVM.Guest.Batch.batchingSound_holds : BatchingSound` (`Guest/Statement/LeanVmGuest.lean`):
  the batching over the model's `π`, sound in the random-permutation model, from its form in VCVio
  (`batchingSound_holds_vcv`, `Guest/Batch/End.lean`);
* `LeanVM.Guest.EndExec.guestExecution_complete_holds : GuestExecutionComplete`
  (`Guest/Statement/LeanVmGuestCompleteness.lean`): the executor runs the guest program to completion
  on the advice `Guest/Statement/LeanVmGuestAdvice.lean` makes from the statement and the witness, on
  every node within the deployed limits; with `LeanVM.adaptiveCompleteness_holds` it gives
  `GuestProverComplete`, the guest's prover's proof accepted on a choice an adversary makes, a
  corollary (`Guest/Statement/Corollaries.lean`).

**The executor on the guest.** `LeanVM.Guest.EndExec.honestExecution_complete_on_accepted_children :
ExecGaps Ks Km E0 X Pro → AdviceComplete honestAdvice` (`Guest/EndExecHonest.lean`): the
executor `LeanVM.Prover.Exec.execute` runs the guest program to completion on the proofs' advice
(`LeanVM.Guest.honestAdvice`, its streams `LeanVM.Guest.Hints.honestStreams`), within `2^30` committed
cells, on every node `GuestExecutionComplete` covers, given `ExecGaps` (`Guest/EndExec.lean`), which
`execGaps` proves (`Guest/EndExecFinal.lean`: the core route's certificates, kernel-checked, the
reference run and its alignment, the hint tracks, the residuals and the termination facts).
`Guest/Statement/LeanVmGuestAdvice.lean`'s advice is that advice
(`LeanVM.Guest.ProverGuest.honestPushes_eq`, `EndExec.prover_guestAdvice_eq`), which gives
`guestExecution_complete_holds`.

The other theorems pinned below are steps: the guest's batching of its children's deferred claims
(`LeanVM.Guest.Batch.children_sound`, and in the random-permutation model `batch_rpm`,
`batch_rpm_bits`, `batch_stream_sound_holds`), `decode_binds`, `guest_sound`, the children a node
`NodeRelation` admits being ones the guest program accepts (`LeanVM.Guest.Child.acceptableChildren`,
`AcceptableChild`, `Guest/AcceptableChild.lean`), and a child the deployed verifier accepts having a
true fresh claim (`LeanVM.Guest.Completeness.freshClaim_holds_of_leanVmVerifier`, from zkvm's
`LeanVM.verifyDeferred_of_leanVmVerifier`). The batching's two-oracle random-oracle model
(`LeanVM.Guest.Batch.batch_rom`, `batch_rom_bits`) is a proof step: its theorems are not pinned here
(`tests/GuestTests/Vc.lean` checks their footprints). The build fails if their axiom footprint ever
grows beyond Lean's three standard axioms. -/

example : LeanVM.Node.MemoryGuestKnowledge LeanVM.Guest.End.decode :=
  LeanVM.Guest.End.guest_knowledge LeanVM.Ram.End.decoderObligations_hold
example : LeanVM.Node.StatementDigestBinds := LeanVM.Guest.Binding.digest_binds
example : LeanVM.Guest.Completeness.GuestExecutionComplete :=
  LeanVM.Guest.EndExec.guestExecution_complete_holds
example : LeanVM.Guest.Batch.BatchingSound := LeanVM.Guest.Batch.batchingSound_holds

/-- info: 'LeanVM.Guest.Batch.children_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Batch.children_sound

/-- info: 'LeanVM.Guest.Batch.batch_rpm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Batch.batch_rpm

/-- info: 'LeanVM.Guest.Batch.batch_rpm_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Batch.batch_rpm_bits

/-- info: 'LeanVM.Guest.Batch.batch_stream_sound_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Batch.batch_stream_sound_holds

/-- info: 'LeanVM.Guest.Batch.batchingSound_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Batch.batchingSound_holds

/-- info: 'LeanVM.Guest.End.guest_knowledge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.guest_knowledge

/-- info: 'LeanVM.Guest.End.decode_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.decode_binds

/-- info: 'LeanVM.Guest.Binding.digest_binds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Binding.digest_binds

/-- info: 'LeanVM.Guest.End.guest_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.guest_sound

/-- info: 'LeanVM.Guest.EndExec.execute_guest_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.EndExec.execute_guest_complete

/-- info: 'LeanVM.Guest.EndExec.aggregate_complete_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.EndExec.aggregate_complete_exec

/--
info: 'LeanVM.Guest.EndExec.honestExecution_complete_on_accepted_children' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanVM.Guest.EndExec.honestExecution_complete_on_accepted_children

/-- info: 'LeanVM.Guest.Child.acceptableChildren' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Child.acceptableChildren

/-- info: 'LeanVM.Guest.EndExec.guestExecution_complete_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.EndExec.guestExecution_complete_holds

/--
info: 'LeanVM.Guest.Completeness.freshClaim_holds_of_leanVmVerifier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanVM.Guest.Completeness.freshClaim_holds_of_leanVmVerifier

/-- **The guest's end theorems**, `Guest/Statement/Theorems.lean`, at the compiled decoder `PD`,
from its facts (`DecoderFacts`, for the proofs' decoder `LeanVM.Guest.End.decode`). -/
theorem Guest.theorems_hold_of {PD : Cost.Ram.Lang.MachineProgram}
    (FD : LeanVM.Ram.End.DecoderFacts PD fun t ↦ LeanVM.Guest.End.decode t.memory) :
    Guest.Statement.Theorems (guestWitnessDecoder := Cost.Ram.compile PD) where
  guestKnowledgeSoundness :=
    LeanVM.Ram.End.guestKnowledge_of_decode LeanVM.Ram.End.decoderObligations_hold FD
  statementDigestBinds := LeanVM.Guest.Binding.digest_binds
  guestExecutionComplete := LeanVM.Guest.EndExec.guestExecution_complete_holds
  batchingSound := LeanVM.Guest.Batch.batchingSound_holds

/-- info: 'Guest.theorems_hold_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Guest.theorems_hold_of

/-- **The guest's end theorems**, `Guest/Statement/Theorems.lean`: the guest's witness named by
the compiled decoder `LeanVM.CostMachine.guestWitnessDecoderProgram`, from its facts
(`LeanVM.Ram.End.decoderFacts`). -/
theorem Guest.theorems_hold :
    Guest.Statement.Theorems
      (guestWitnessDecoder := LeanVM.CostMachine.guestWitnessDecoderProgram) :=
  Guest.theorems_hold_of (LeanVM.Ram.End.decoderFacts LeanVM.Ram.End.decoderObligations_hold)

/-- info: 'Guest.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Guest.theorems_hold

/-- info: 'LeanVM.CostMachine.encode_decoding_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.CostMachine.encode_decoding_injective

/-- The end theorems' statement, pinned: the decoder program named, no hypothesis. -/
example :
    Guest.Statement.Theorems
      (guestWitnessDecoder := LeanVM.CostMachine.guestWitnessDecoderProgram) :=
  Guest.theorems_hold

/-- info: 'LeanVM.Guest.Completeness.GuestChoice.toChoice_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Completeness.GuestChoice.toChoice_valid

/-- **Every corollary**, `Guest/Statement/Corollaries.lean`, for the compiled extractor and
decoder programs: from `Zkvm.theorems_hold`, `Executable.theorems_hold` and `Guest.theorems_hold`. -/
theorem Guest.corollaries_hold :
    Guest.Statement.Corollaries
      (leanVmKnowledgeExtractor := LeanVM.CostMachine.knowledgeExtractorProgram)
      (guestWitnessDecoder := LeanVM.CostMachine.guestWitnessDecoderProgram) :=
  Guest.corollaries_of_theorems Zkvm.theorems_hold Executable.theorems_hold Guest.theorems_hold

/-- info: 'Guest.corollaries_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Guest.corollaries_hold

end
