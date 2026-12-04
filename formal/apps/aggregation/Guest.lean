module

public import Zkvm
public import Executable
public import Guest.Batch.Children
public import Guest.Batch.Rpm
public import Guest.Batch.Transcript
public import Guest.EndRpm
public import Guest.CompletenessBounds.Closed
public import Guest.FreshClaim
public import Guest.EndExecHonest
public import Guest.EndExecFinal
public import Guest.Statement.Theorems
public import Guest.Statement.Corollaries
public import Guest.WithHash
public import Guest.Corollaries
public import Guest.Cost.End.DecoderFacts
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
`Cost/Compile.lean`), within `guestWitnessDecoderSizeBound` (`Guest/Cost/End/DecoderSize.lean`) and
computing `decode` on every valid execution within leanVM's limits within its budget
(`Guest/Cost/End/DecoderFacts.lean`: `decoderFacts`, its price `Guest/Cost/Price/Decoder/`).
`theorems_hold` and `corollaries_hold` take no hypothesis (the `example` after `theorems_hold` pins
the statement). Its fields are proved by `theorems_hold_of`, for any decoder program with the facts
its compilation must provide for `decode` (`DecoderFacts`), whose decodings explain the input by
`guest_knowledge`.

Each theorem below proves a proposition of `Statement/`, in the
random-permutation model where an adversary is involved, except the memory-decoder forms
`MemoryGuestKnowledge` and `MemoryAggregateSound`, which are `guest`'s own definitions
(`Guest/EndKnow.lean`, `Guest/EndRpm.lean`), steps to `Statement`'s `GuestKnowledgeSoundness` and
`AggregateSound`; the final `example`, after `theorems_hold`, checks the end theorem against
`Guest.Statement.Theorems` itself:

* `LeanVM.Guest.End.guest_knowledge : MemoryGuestKnowledge decode` (`guest`'s
  definition) and `LeanVM.Guest.Binding.digest_binds : StatementDigestBinds`
  (`Guest/Statement/LeanVmGuest.lean`;
  with `LeanVM.knowledgeSoundness_holds` they compose to `LeanVM.Guest.End.aggregate_sound_outer :
  MemoryAggregateSound decode transcriptExtractor`): the leanISA guest program, its
  witness named by the decoder of memories `LeanVM.Guest.End.decode`
  (`Guest/EndFinal.lean`); `GuestKnowledgeSoundness D` of
  `Guest/Statement/LeanVmGuest.lean` follows
  for a decoder program `D` that computes it within its size bound and budget
  (`LeanVM.Ram.End.guestKnowledge_of_decode`), the compiled
  `LeanVM.CostMachine.guestWitnessDecoderProgram`;
* `LeanVM.Guest.Batch.batch_sound_holds : BatchingSound` (`Guest/Statement/LeanVmGuest.lean`): the
  batching over the model's `π`, sound in the random-permutation model (`Batch/Transcript.lean`);
* `LeanVM.Guest.EndExec.guestExecution_complete_holds : GuestExecutionComplete`
  (`Guest/Statement/LeanVmGuestCompleteness.lean`): the executor runs the guest program to completion on
  the advice `Guest/Statement/LeanVmGuestAdvice.lean` makes from the statement and the witness, on every node
  within the deployed limits whose children the verifier accepts, unless a child's proof exhibits a
  Keccak-256 collision (`OpeningsCollide`); with `LeanVM.adaptiveCompleteness_holds` it gives
  `GuestProverComplete`, the guest's prover's proof accepted on a choice an adversary makes, a
  corollary (`Guest/Statement/Corollaries.lean`).

**The executor on the guest.** `LeanVM.Guest.EndExec.honestExecution_complete_on_accepted_children :
ExecGaps Ks Km E0 X Pro → AdviceComplete honestAdvice` (`Guest/EndExecHonest.lean`): the
executor `LeanVM.Prover.Exec.execute` runs the guest program to completion on the proofs' advice
(`LeanVM.Guest.honestAdvice`, its streams `LeanVM.Guest.Hints.honestStreams`), within `2^30` committed
cells, on every node `GuestExecutionComplete` covers unless a child's proof exhibits a Keccak-256
collision (`OpeningsCollide`), given `ExecGaps`
(`Guest/EndExec.lean`), which `execGaps` proves (`Guest/EndExecFinal.lean`: the core
route's certificates, kernel-checked, the reference run and its alignment, the hint tracks, the residuals
and the termination facts). `Guest/Statement/LeanVmGuestAdvice.lean`'s advice is that advice
(`LeanVM.Guest.ProverGuest.honestPushes_eq`, `EndExec.prover_guestAdvice_eq`), which gives
`guestExecution_complete_holds`.

The other theorems pinned below are steps or corollaries: the guest's batching
of its children's deferred claims (`LeanVM.Guest.Batch.children_sound`, and in the
random-permutation model `batch_rpm`, `batch_rpm_bits`, `batch_stream_sound_holds`), `decode_binds`, `guest_sound`,
`aggregate_knowledge`, the guest's completeness on the children it accepts
(`LeanVM.Guest.Budget.guest_complete_on_acceptable_children`, `AcceptableChild`,
`Guest/AcceptableChild.lean`; a node `NodeRelation` admits has such children, or a child's
proof exhibits a Keccak-256 collision, by `LeanVM.Guest.Child.acceptableChildren_or_collide`; an
honest proof's child is one, by `LeanVM.Guest.Budget.guest_child_complete` (`Guest/Prover/EndChild.lean`), so the executor runs the guest program to completion on honest children with no collision alternative (`LeanVM.Guest.EndExec.guestExecution_complete_on_honest_children`, `guestExecution_complete_on_verified_honest_children`, `Guest/Prover/EndExec.lean`); a child the deployed verifier
accepts has a true fresh claim, by `LeanVM.Guest.Completeness.freshClaim_holds_of_leanVmVerifier`,
from zkvm's `LeanVM.verifyDeferred_of_leanVmVerifier`), and the guest's completeness within its
deployed budget (`LeanVM.Guest.Budget.guest_complete`, `guest_complete_numeric`).
The batching's two-oracle random-oracle model (`LeanVM.Guest.Batch.batch_rom`, `batch_rom_bits`) is a
proof step: its theorems are not pinned here (`tests/GuestTests/Vc.lean` checks their
footprints). The build fails if their axiom footprint ever grows beyond Lean's three standard axioms. -/

example : LeanVM.Node.MemoryGuestKnowledge LeanVM.Guest.End.decode :=
  LeanVM.Guest.End.guest_knowledge
example : LeanVM.Node.StatementDigestBinds := LeanVM.Guest.Binding.digest_binds
example : LeanVM.Node.MemoryAggregateSound LeanVM.Guest.End.decode
    LeanVM.transcriptExtractor :=
  LeanVM.Guest.End.aggregate_sound_outer
example : LeanVM.Guest.Completeness.GuestExecutionComplete :=
  LeanVM.Guest.EndExec.guestExecution_complete_holds
example : LeanVM.Guest.Completeness.GuestCompleteOnAcceptableChildren :=
  LeanVM.Guest.Budget.guest_complete_on_acceptable_children
example : LeanVM.Guest.Batch.BatchingSound := LeanVM.Guest.Batch.batch_sound_holds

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

/-- info: 'LeanVM.Guest.Batch.batch_sound_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Batch.batch_sound_holds

/-- info: 'LeanVM.Guest.End.guest_knowledge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.guest_knowledge

/-- info: 'LeanVM.Guest.End.decode_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.decode_binds

/-- info: 'LeanVM.Guest.Binding.digest_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Binding.digest_binds

/-- info: 'LeanVM.Guest.End.aggregate_sound_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.aggregate_sound_outer

/-- info: 'LeanVM.Guest.End.aggregate_knowledge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.aggregate_knowledge

/-- info: 'LeanVM.Guest.End.aggregate_complete_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.aggregate_complete_of

/-- info: 'LeanVM.Guest.End.guest_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.End.guest_sound

/-- info: 'LeanVM.Guest.Budget.guest_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Budget.guest_complete

/-- info: 'LeanVM.Guest.Budget.guestComplete_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Budget.guestComplete_mono

/-- info: 'LeanVM.Guest.Budget.guest_complete_numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Budget.guest_complete_numeric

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

/-- info: 'LeanVM.Guest.Child.acceptableChildren_or_collide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Child.acceptableChildren_or_collide

/-- info: 'LeanVM.Guest.EndExec.guestExecution_complete_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.EndExec.guestExecution_complete_holds

/-- info: 'LeanVM.Guest.Budget.guest_complete_on_acceptable_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Budget.guest_complete_on_acceptable_children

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
  guestKnowledgeSoundness := LeanVM.Ram.End.guestKnowledge_of_decode FD
  statementDigestBinds := LeanVM.Guest.Binding.digest_binds
  guestExecutionComplete := LeanVM.Guest.EndExec.guestExecution_complete_holds
  batchingSound := LeanVM.Guest.Batch.batch_sound_holds

/-- info: 'Guest.theorems_hold_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Guest.theorems_hold_of

/-- **The guest's end theorems**, `Guest/Statement/Theorems.lean`: the guest's witness named by
the compiled decoder `LeanVM.CostMachine.guestWitnessDecoderProgram`, from its facts
(`LeanVM.Ram.End.decoderFacts`). -/
theorem Guest.theorems_hold :
    Guest.Statement.Theorems
      (guestWitnessDecoder := LeanVM.CostMachine.guestWitnessDecoderProgram) :=
  Guest.theorems_hold_of LeanVM.Ram.End.decoderFacts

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

example : LeanVM.Guest.Completeness.GuestChildComplete := LeanVM.Guest.Budget.guest_child_complete

/-- info: 'LeanVM.Guest.Completeness.GuestChoice.toChoice_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Completeness.GuestChoice.toChoice_valid

/-- info: 'LeanVM.Guest.Budget.guest_child_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Budget.guest_child_complete

/--
info: 'LeanVM.Guest.EndExec.guestExecution_complete_on_honest_children' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanVM.Guest.EndExec.guestExecution_complete_on_honest_children

/--
info: 'LeanVM.Guest.EndExec.guestExecution_complete_on_verified_honest_children' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanVM.Guest.EndExec.guestExecution_complete_on_verified_honest_children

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
