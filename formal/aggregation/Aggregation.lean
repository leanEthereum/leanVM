module

public import Snark.EndToEnd.LeanVM
public import Snark.EndToEnd.LeanVMRpm
public import Aggregation.Guest.Batch.Children
public import Aggregation.Guest.Batch.Rpm
public import Aggregation.Guest.Batch.Transcript
public import Aggregation.Guest.EndRpm
public import Aggregation.Guest.Budget.Closed
public import Aggregation.Prover.EndChild
public import Snark.Verifier.Defers
public import Isa.Execute.Sound
public import Isa.Execute.Complete
public import Snark.Prover.ExecuteCompleteX
public import Aggregation.Guest.HonestChildren
public import Aggregation.Guest.EndExecHonest
public import Aggregation.Guest.EndExecFinal
public import XmssSecurity.Rpm
public import Sphincs.Security
public import LeanDa.End
public import Aggregation.Statement.Theorems
public import Aggregation.Statement.Corollaries
public import Snark.FiatShamir.WithHash
public import Aggregation.Guest.WithHash
public import Snark.Cost.KnowledgeExtractor
public import Aggregation.Guest.DecoderProgram
public import Aggregation.Cost.DecoderSpec
public import Aggregation.Cost.Bounds.Guest.Budget
public import Aggregation.Cost.GuestDecoding
public import Snark.Wire.OneEncoding
public import Snark.Wire.Honest
public import Aggregation.Guest.CoreMode.HeapLocSound
public import Aggregation.Guest.CoreMode.HeapLocLoop

public section

/-! # The end theorems of leanVM

`LeanVM.theorems_hold` (at the end) proves `Aggregation.Statement.Theorems` (`Aggregation/Statement/Theorems.lean`): every
end statement of the repository, leanXMSS's, leanSPHINCS's and LeanDA's included, in one theorem.
`LeanVM.corollaries_of_theorems` proves `Aggregation.Statement.Corollaries` (`Aggregation/Statement/Corollaries.lean`) from
the fields of `Aggregation.Statement.Theorems` alone, and `LeanVM.corollaries_hold` for the compiled extractor
and decoder programs (`LeanVM.Cost.compiledKnowledgeExtractor`,
`LeanVM.Cost.compiledGuestWitnessDecoder`).

**The guest decoder.** `Aggregation.Statement.Theorems` takes the guest program's decoder as a cost-machine
program too (`GuestKnowledgeSoundness`, `Aggregation/Statement/LeanVmGuest.lean`):
`LeanVM.Cost.compiledGuestWitnessDecoder`, the
proofs' decoder `LeanVM.Guest.End.decode` compiled (`Aggregation/Cost/Decoder/`, its top `decTopC`),
within `guestWitnessDecoderSizeBound` (`Cost/DecoderSize.lean`) and computing `decode` on every valid
execution within leanVM's limits (`Cost/DecoderSpec.lean`: `decoderProgram_spec`) within its budget
(`LeanVM.Cost.Bounds.Guest.decoderPriceWithinBudget : DecoderPriceWithinBudget`,
`Cost/Bounds/Guest/Budget.lean`). `theorems_hold` and
`corollaries_hold` take no hypothesis (the `example` after `theorems_hold` pins the statement).
Its fields are proved by `theorems_of_decoderSpec`, for any decoder program meeting
`DecoderProgramSpec` for a decoder whose decodings explain the input (`DecoderExplains`,
`Aggregation/Guest/DecoderProgram.lean`); `theorems_hold_of_decode` takes that decoder to be `decode`,
whose decodings explain the input by `guest_knowledge`.

**The extractor.** `Aggregation.Statement.Theorems` takes the extractor as a cost-machine program
(`Snark/Statement/CostMachine.lean`): `compiledKnowledgeExtractor` (`Cost/KnowledgeExtractor.lean`), the
knowledge extractor `transcriptExtractor` (`Snark/EndToEnd/KnowledgeSoundness.lean`, the
agreement-set extractor of `Snark/Extraction/AS/Lite.lean`) compiled (`Cost/AS/Top.lean`)
behind an entry (`Cost/AS/Program.lean`). Its size is within `leanVmKnowledgeExtractorSizeBound`
(`Cost/AS/ProgramSize.lean`), and the extractor it computes within its budget is
`transcriptExtractor` (`LeanVM.Cost.extractorOf_extractorProgram`), for which
`knowledgeSoundness_holds` is proved; its price is within `leanVmKnowledgeExtractorBudget`
wherever it extracts (`LeanVM.Cost.AS.asPrice_within`, `Cost/AS/End.lean`).

Each theorem below proves a proposition of `Statement/` (`statement.tex`), in the
random-permutation model where an adversary is involved, except the memory-decoder forms
`MemoryGuestKnowledge` and `MemoryAggregateSound`, which are `lean_vm`'s own definitions
(`Guest/EndKnow.lean`, `Guest/EndRpm.lean`), steps to `Statement`'s `GuestKnowledgeSoundness` and
`AggregateSound`; the final `example`, after `theorems_hold`, checks the end theorem against
`Aggregation.Statement.Theorems` itself:

* `LeanVM.knowledgeSoundness_holds : KnowledgeSoundness transcriptExtractor` and
  `LeanVM.completeness_holds : Completeness` (`Snark/Statement/LeanVm.lean`): the verifier, knowledge
  sound for the straight-line extractor `transcriptExtractor`, and complete;
* `LeanVM.Guest.End.guest_knowledge : MemoryGuestKnowledge guestProgram decode` (`lean_vm`'s
  definition) and `LeanVM.Guest.Binding.digest_binds : StatementDigestBinds`
  (`Aggregation/Statement/LeanVmGuest.lean`;
  with `knowledgeSoundness_holds` they compose to `LeanVM.Guest.End.aggregate_sound_outer :
  MemoryAggregateSound guestProgram decode transcriptExtractor`): the leanISA guest program, its
  witness named by the decoder of memories `LeanVM.Guest.End.decode`
  (`Aggregation/Guest/EndFinal.lean`); `GuestKnowledgeSoundness D` of
  `Aggregation/Statement/LeanVmGuest.lean` follows
  for a decoder program `D` that computes it within its size bound and budget
  (`LeanVM.Guest.End.guestKnowledge_of_decode`), the compiled
  `LeanVM.Cost.compiledGuestWitnessDecoder`;
* `LeanVM.Guest.Batch.batch_sound_holds : BatchingSound` (`Aggregation/Statement/LeanVmGuest.lean`): the
  batching over the model's `π`, sound in the random-permutation model (`Batch/Transcript.lean`);
* `LeanVM.Guest.EndExec.guestExecution_complete_holds : GuestExecutionComplete`
  (`Aggregation/Statement/LeanVmGuestCompleteness.lean`): the executor runs the guest program to completion on
  the advice `Aggregation/Statement/LeanVmGuestProver.lean` makes from the statement and the witness, on every node
  within the deployed limits whose children the verifier accepts, unless a child's proof exhibits a
  Keccak-256 collision (`OpeningsCollide`); with `completeness_holds` it gives
  `GuestProverComplete` (`Aggregation/Statement/Corollaries.lean`), the guest's prover's proof accepted.

**The executor on the guest.** `LeanVM.Guest.EndExec.honestExecution_complete_on_accepted_children :
ExecGaps Ks Km E0 X Pro → AdviceComplete honestAdvice` (`Aggregation/Guest/EndExecHonest.lean`): the
executor `LeanVM.Prover.Exec.execute` runs the guest program to completion on the proofs' advice
(`LeanVM.Guest.honestAdvice`, its streams `LeanVM.Guest.Hints.honestStreams`), within `2^30` committed
cells, on every node `GuestExecutionComplete` covers unless a child's proof exhibits a Keccak-256
collision (`OpeningsCollide`), given `ExecGaps`
(`Aggregation/Guest/EndExec.lean`), which `execGaps` proves (`Aggregation/Guest/EndExecFinal.lean`: the core
route's certificates, kernel-checked, the reference run and its alignment, the hint tracks, the residuals
and the termination facts). `Aggregation/Statement/LeanVmGuestProver.lean`'s advice is that advice
(`LeanVM.Guest.ProverGuest.honestPushes_eq`, `EndExec.prover_guestAdvice_eq`), which gives
`guestExecution_complete_holds`.

The other theorems pinned below are steps or corollaries: the bounds' numbers (the soundness and
completeness errors, and the compiled extractor's price, `LeanVM.Cost.Bounds.AS.extractL_cost`,
`LeanVM.Cost.Bounds.AS.asPrice_le`, `LeanVM.Cost.AS.asPrice_within`), the guest's batching
of its children's deferred claims (`LeanVM.Guest.Batch.children_sound`, and in the
random-permutation model `batch_rpm`, `batch_rpm_bits`, `batch_stream_sound_holds`), `decode_binds`, `guest_sound`,
`aggregate_knowledge`, the guest's completeness on the children it accepts
(`LeanVM.Guest.Budget.guest_complete_on_acceptable_children`, `AcceptableChild`,
`Aggregation/Guest/AcceptableChild.lean`; a node `NodeRelation` admits has such children, or a child's
proof exhibits a Keccak-256 collision, by `LeanVM.Guest.Child.acceptableChildren_or_collide`, and
an honest proof by `guest_child_complete`; a proof the verifier accepts, the deferring verifier
accepts with exactly one claim, a true one, by `LeanVM.verifyDeferred_of_leanVmVerifier`, so a
child the deployed verifier accepts has a true fresh claim, by
`LeanVM.Guest.Completeness.freshClaim_holds_of_leanVmVerifier`), the executor on honest children
(`LeanVM.Guest.EndExec.guestExecution_complete_on_honest_children`, with no collision alternative, and `guestExecution_complete_on_verified_honest_children`, the fresh claims' truth
replaced by the deployed verifier's acceptance), and the guest's completeness within its deployed budget
(`LeanVM.Guest.Budget.guest_complete`, `guest_complete_numeric`).
The two-oracle random-oracle model the proofs pass through (`Snark/FiatShamir/Rom/Statement.lean`:
`LeanVM.knowledgeSoundnessRomAS`, `LeanVM.completenessRom_holds`; the batching's
`LeanVM.Guest.Batch.batch_rom`, `batch_rom_bits`) is a proof step: its theorems are not pinned here
(`tests/LeanVMTests/Protocol/` and `tests/AggregationTests/Guest/Vc.lean` check their footprints).
The build fails if their axiom footprint ever grows beyond Lean's three standard axioms. -/

example : LeanVM.KnowledgeSoundness LeanVM.transcriptExtractor := LeanVM.knowledgeSoundness_holds
example : LeanVM.Completeness := LeanVM.completeness_holds
example : LeanVM.Node.MemoryGuestKnowledge LeanVM.Guest.guestProgram LeanVM.Guest.End.decode :=
  LeanVM.Guest.End.guest_knowledge
example : LeanVM.Node.StatementDigestBinds := LeanVM.Guest.Binding.digest_binds
example : LeanVM.Node.MemoryAggregateSound LeanVM.Guest.guestProgram LeanVM.Guest.End.decode
    LeanVM.transcriptExtractor :=
  LeanVM.Guest.End.aggregate_sound_outer
example : LeanVM.Guest.Completeness.GuestExecutionComplete :=
  LeanVM.Guest.EndExec.guestExecution_complete_holds
example : LeanVM.Guest.Completeness.GuestCompleteOnAcceptableChildren :=
  LeanVM.Guest.Budget.guest_complete_on_acceptable_children
example : LeanVM.Guest.Completeness.GuestChildComplete := LeanVM.Guest.Budget.guest_child_complete
example : LeanVM.Guest.Batch.BatchingSound := LeanVM.Guest.Batch.batch_sound_holds

/-- info: 'LeanVM.knowledgeSoundness_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.knowledgeSoundness_holds

/-- info: 'LeanVM.Cost.Bounds.AS.extractL_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Cost.Bounds.AS.extractL_cost

/-- info: 'LeanVM.Cost.Bounds.AS.asPrice_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Cost.Bounds.AS.asPrice_le

/-- info: 'LeanVM.Cost.AS.asPrice_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Cost.AS.asPrice_within

/-- info: 'LeanVM.soundnessRpmAS_le_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.soundnessRpmAS_le_statement

/-- info: 'LeanVM.completenessError_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.completenessError_le

/-- info: 'LeanVM.completeness_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.completeness_holds

/-- info: 'LeanVM.Rpm.completenessRpm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Rpm.completenessRpm_le

/-- info: 'LeanVM.keccak256_eq_rpm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.keccak256_eq_rpm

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

/-- info: 'LeanVM.Guest.EndExec.guestExecution_complete_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.EndExec.guestExecution_complete_holds

/-- info: 'LeanVM.Guest.Budget.guest_complete_on_acceptable_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Budget.guest_complete_on_acceptable_children

/-- info: 'LeanVM.Guest.Budget.guest_child_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Budget.guest_child_complete

/-- info: 'LeanVM.verifyDeferredWith_of_leanVmVerifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.verifyDeferredWith_of_leanVmVerifier

/-- info: 'LeanVM.verifyDeferred_of_leanVmVerifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.verifyDeferred_of_leanVmVerifier

/--
info: 'LeanVM.Guest.Completeness.freshClaim_holds_of_leanVmVerifier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanVM.Guest.Completeness.freshClaim_holds_of_leanVmVerifier

/-! ## The proof on the wire

The end theorems are about structured proofs; the wire encoding is a compression layer
(`Snark/Wire/Encoding.lean`: `Proof.toBytes`, `Proof.fromBytes`, transcriptions of leanVM's
`crates/verifier/src/wire.rs`). It is lossless on honest proofs and the only encoding of its
proof:

* `LeanVM.Wire.roundTrip : RoundTripStatement`: a proof whose phases one Merkle tree each opens,
  within the decoding's bounds (`WireDecodable`), decodes from its encoding;
* `LeanVM.Wire.proveWithHash_wireDecodable`: the honest prover's proofs are such proofs, so the
  round trip applies to them (`Snark/Wire/Honest.lean`);
* `LeanVM.Wire.oneEncoding : OneEncodingStatement`: bytes that decode to a proof are its encoding.

That `Proof.toBytes` and `Proof.fromBytes` are the Rust's is test evidence (`scripts/wire-diff.py`).
The pruning idea and its formalization on leanerVM's main branch are scaraven's
(https://github.com/scaraven). -/

/-- info: 'LeanVM.Wire.roundTrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Wire.roundTrip

/-- info: 'LeanVM.Wire.proveWithHash_wireDecodable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Wire.proveWithHash_wireDecodable

/-- info: 'LeanVM.Wire.oneEncoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Wire.oneEncoding

/-! ## The executor

`LeanVM.Prover.Exec.execute_sound`: an execution the executor `LeanVM.Prover.Exec.execute`
(`Isa/Statement/Execute.lean`) returns is a valid execution of the program on the public input,
whatever the hints and streams (`Isa/Execute/Sound.lean`). -/

/-- info: 'LeanVM.Prover.Exec.execute_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Prover.Exec.execute_sound

/-! `LeanVM.Prover.Exec.execute_complete`: the executor returns an execution of a program's valid
execution's step count, its memory the reference's where written, given an invariant of its states
that satisfies the invariant rule (`Isa/Execute/Complete.lean`). -/

/-- info: 'LeanVM.Prover.Exec.execute_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Prover.Exec.execute_complete

/-! `LeanVM.Prover.Exec.execute_completeX`: moreover, given an invariant keeping the cells the
executor touches below `2^κ`, that execution is valid, runs the reference's instructions, and
commits no more cells than the reference (`Snark/Prover/ExecuteCompleteX.lean`). -/

/-- info: 'LeanVM.Prover.Exec.execute_completeX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Prover.Exec.execute_completeX

/-- **Every end theorem**, `Aggregation/Statement/Theorems.lean`, at the extractor
`LeanVM.Cost.compiledKnowledgeExtractor` and any decoder program `decoderProgram` meeting its
specification
(`Aggregation/Guest/DecoderProgram.lean`). That specification has two parts. First, the program
computes a decoder of executions `decoder` on every valid execution within leanVM's limits, within
its size bound and budget (`DecoderProgramSpec`). Second, that decoder's decodings explain the public input
(`DecoderExplains`). -/
theorem LeanVM.theorems_of_decoderSpec {decoderProgram : LeanVM.Cost.MachineProgram}
    {decoder : LeanVM.Semantics.Execution LeanVM.Guest.guestProgram →
      LeanVM.Node.SeedStatementAndWitness}
    (hspec : LeanVM.Guest.End.DecoderProgramSpec decoderProgram decoder)
    (hexplains : LeanVM.Guest.End.DecoderExplains decoder) :
    Statement.Theorems (leanVmKnowledgeExtractor := LeanVM.Cost.compiledKnowledgeExtractor)
      (guestWitnessDecoder := decoderProgram) where
  leanVmKnowledgeSoundness := by
    rw [LeanVM.Cost.extractorOf_extractorProgram]
    exact LeanVM.knowledgeSoundness_holds
  leanVmCompleteness := LeanVM.completeness_holds
  guestKnowledgeSoundness := LeanVM.Guest.End.guestKnowledge_of_spec hspec hexplains
  statementDigestBinds := LeanVM.Guest.Binding.digest_binds
  guestExecutionComplete := LeanVM.Guest.EndExec.guestExecution_complete_holds
  batchingSound := LeanVM.Guest.Batch.batch_sound_holds
  leanXmssStronglyUnforgeable := XmssSecurity.leanXmss_rpm_security
  leanSphincsStronglyUnforgeable := Sphincs.leanSphincsStronglyUnforgeable
  leanDaComplete := LeanDa.leanDa_complete
  leanDaPositionBinding := LeanDa.leanDa_positionBinding_rpm
  leanDaMembershipSound := LeanDa.leanDa_membershipSound_rpm

/-- info: 'LeanVM.theorems_of_decoderSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.theorems_of_decoderSpec

/-- **Every end theorem**, for a decoder program that computes `LeanVM.Guest.End.decode` (read off
the memory) within its size bound and budget on every valid execution within leanVM's limits: that
hypothesis alone (`DecoderProgramSpec`). -/
theorem LeanVM.theorems_hold_of_decode {decoderProgram : LeanVM.Cost.MachineProgram}
    (hspec : LeanVM.Guest.End.DecoderProgramSpec decoderProgram
      fun t ↦ LeanVM.Guest.End.decode t.memory) :
    Statement.Theorems (leanVmKnowledgeExtractor := LeanVM.Cost.compiledKnowledgeExtractor)
      (guestWitnessDecoder := decoderProgram) :=
  LeanVM.theorems_of_decoderSpec hspec LeanVM.Guest.End.decoderExplains_decode

/-- info: 'LeanVM.theorems_hold_of_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.theorems_hold_of_decode

/-- **Every end theorem**, `Aggregation/Statement/Theorems.lean`: the guest's witness named by the compiled
decoder `LeanVM.Cost.compiledGuestWitnessDecoder`, its price within its budget
(`LeanVM.Cost.Bounds.Guest.decoderPriceWithinBudget`), the extractor
`LeanVM.Cost.compiledKnowledgeExtractor`. -/
theorem LeanVM.theorems_hold :
    Statement.Theorems (leanVmKnowledgeExtractor := LeanVM.Cost.compiledKnowledgeExtractor)
      (guestWitnessDecoder := LeanVM.Cost.compiledGuestWitnessDecoder) :=
  LeanVM.theorems_hold_of_decode
    (LeanVM.Cost.decoderProgram_spec LeanVM.Cost.Bounds.Guest.decoderPriceWithinBudget)

/-- info: 'LeanVM.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.theorems_hold

/-- info: 'LeanVM.Cost.Bounds.Guest.decoderPriceWithinBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Cost.Bounds.Guest.decoderPriceWithinBudget

/-- info: 'LeanVM.Cost.encodeValue_decoded_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Cost.encodeValue_decoded_injective

/-- The end theorems' statement, pinned: the programs named, no hypothesis. -/
example :
    Statement.Theorems (leanVmKnowledgeExtractor := LeanVM.Cost.compiledKnowledgeExtractor)
      (guestWitnessDecoder := LeanVM.Cost.compiledGuestWitnessDecoder) :=
  LeanVM.theorems_hold

open OracleComp in
/-- **The corollaries follow from the end theorems**, field by field: `aggregateSound` from
`leanVmKnowledgeSoundness`, `guestKnowledgeSoundness` and `statementDigestBinds` (an accepted proof
whose extracted execution decodes, by `guestKnowledgeSoundness`, to a statement of the accepted
digest, which `statementDigestBinds` identifies with the accepted statement or turns into a
collision); `guestProverComplete` from `guestExecutionComplete` and `leanVmCompleteness` (the
guest's prover proves the execution the executor returns with the honest prover). -/
theorem LeanVM.corollaries_of_theorems {extractorProgram decoderProgram : LeanVM.Cost.MachineProgram}
    (h : Statement.Theorems (leanVmKnowledgeExtractor := extractorProgram)
      (guestWitnessDecoder := decoderProgram)) :
    Statement.Corollaries (leanVmKnowledgeExtractor := extractorProgram)
      (guestWitnessDecoder := decoderProgram) where
  aggregateSound := by
    intro A Q hA
    refine le_trans (prEvent_mono _ _ _ ?_) (h.leanVmKnowledgeSoundness A Q hA)
    rintro ⟨prog, input, π, b, T⟩ ⟨s, hb, hprog, hpub, hs, hno⟩
    dsimp only at hprog
    subst hprog
    refine ⟨hb, ?_⟩
    rintro ⟨t, hx, hv, hl⟩
    obtain ⟨d, hdec, hd, hrel⟩ := h.guestKnowledgeSoundness input t hv hl
    refine hno ⟨t, d, hx, hdec, ?_⟩
    rcases h.statementDigestBinds _ _ _ _
        (hrel.hasBytecodeShape.trans hs.hasBytecodeShape.symm) (hd.trans hpub) with ⟨h1, h2⟩ | hc
    · exact Or.inl ⟨h1, h2, h1 ▸ h2 ▸ hrel⟩
    · exact Or.inr hc
  guestProverComplete s w hrel hlim :=
    (h.guestExecutionComplete s w hrel hlim).imp_left fun ⟨_, he, hv, hl, hsz⟩ _ hρ ↦
      LeanVM.Guest.EndExec.guestProve_complete he hv hl hsz hρ h.leanVmCompleteness

/-- info: 'LeanVM.corollaries_of_theorems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.corollaries_of_theorems

/-- **Every corollary**, `Aggregation/Statement/Corollaries.lean`, for the compiled extractor and decoder
programs. -/
theorem LeanVM.corollaries_hold :
    Statement.Corollaries (leanVmKnowledgeExtractor := LeanVM.Cost.compiledKnowledgeExtractor)
      (guestWitnessDecoder := LeanVM.Cost.compiledGuestWitnessDecoder) :=
  LeanVM.corollaries_of_theorems LeanVM.theorems_hold

/-- info: 'LeanVM.corollaries_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.corollaries_hold

end
