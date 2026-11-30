module

public import Snark
public import Guest.Batch.Children
public import Guest.Batch.Rpm
public import Guest.Batch.Transcript
public import Guest.EndRpm
public import Guest.Budget.Closed
public import Guest.Prover.EndChild
public import Guest.HonestChildren
public import Guest.EndExecHonest
public import Guest.EndExecFinal
public import Guest.Statement.Theorems
public import Guest.Statement.Corollaries
public import Guest.WithHash
public import Guest.DecoderProgram
public import Guest.Cost.DecoderSpec
public import Guest.Cost.Bounds.Guest.Budget
public import Guest.Cost.GuestDecoding
public import Guest.CoreMode.HeapLocSound
public import Guest.CoreMode.HeapLocLoop

public section

/-! # The end theorems of the guest program

`Guest.theorems_hold` (at the end) proves `Guest.Statement.Theorems`
(`Guest/Statement/Theorems.lean`), the guest program's end statements, for the compiled
decoder program `LeanVM.Cost.compiledGuestWitnessDecoder`. `Guest.corollaries_of_theorems`
proves `Guest.Statement.Corollaries` (`Guest/Statement/Corollaries.lean`) from the fields
of leanVM's end theorems (`Snark.Statement.Theorems`, proved in `snark/Snark.lean`) and of the
guest's alone, and `Guest.corollaries_hold` for the compiled extractor and decoder programs
(`LeanVM.Cost.compiledKnowledgeExtractor`, `LeanVM.Cost.compiledGuestWitnessDecoder`), from
`Snark.theorems_hold` and `Guest.theorems_hold`.

**The guest decoder.** `Guest.Statement.Theorems` takes the guest program's decoder as a
cost-machine program (`GuestKnowledgeSoundness`, `Guest/Statement/LeanVmGuest.lean`):
`LeanVM.Cost.compiledGuestWitnessDecoder`, the
proofs' decoder `LeanVM.Guest.End.decode` compiled (`Guest/Cost/Decoder/`, its top `decTopC`),
within `guestWitnessDecoderSizeBound` (`Cost/DecoderSize.lean`) and computing `decode` on every valid
execution within leanVM's limits (`Cost/DecoderSpec.lean`: `decoderProgram_spec`) within its budget
(`LeanVM.Cost.Bounds.Guest.decoderPriceWithinBudget : DecoderPriceWithinBudget`,
`Cost/Bounds/Guest/Budget.lean`). `theorems_hold` and
`corollaries_hold` take no hypothesis (the `example` after `theorems_hold` pins the statement).
Its fields are proved by `theorems_of_decoderSpec`, for any decoder program meeting
`DecoderProgramSpec` for a decoder whose decodings explain the input (`DecoderExplains`,
`Guest/DecoderProgram.lean`); `theorems_hold_of_decode` takes that decoder to be `decode`,
whose decodings explain the input by `guest_knowledge`.

Each theorem below proves a proposition of `Statement/` (`statement.tex`), in the
random-permutation model where an adversary is involved, except the memory-decoder forms
`MemoryGuestKnowledge` and `MemoryAggregateSound`, which are `guest`'s own definitions
(`Guest/EndKnow.lean`, `Guest/EndRpm.lean`), steps to `Statement`'s `GuestKnowledgeSoundness` and
`AggregateSound`; the final `example`, after `theorems_hold`, checks the end theorem against
`Guest.Statement.Theorems` itself:

* `LeanVM.Guest.End.guest_knowledge : MemoryGuestKnowledge guestProgram decode` (`guest`'s
  definition) and `LeanVM.Guest.Binding.digest_binds : StatementDigestBinds`
  (`Guest/Statement/LeanVmGuest.lean`;
  with `LeanVM.knowledgeSoundness_holds` they compose to `LeanVM.Guest.End.aggregate_sound_outer :
  MemoryAggregateSound guestProgram decode transcriptExtractor`): the leanISA guest program, its
  witness named by the decoder of memories `LeanVM.Guest.End.decode`
  (`Guest/EndFinal.lean`); `GuestKnowledgeSoundness D` of
  `Guest/Statement/LeanVmGuest.lean` follows
  for a decoder program `D` that computes it within its size bound and budget
  (`LeanVM.Guest.End.guestKnowledge_of_decode`), the compiled
  `LeanVM.Cost.compiledGuestWitnessDecoder`;
* `LeanVM.Guest.Batch.batch_sound_holds : BatchingSound` (`Guest/Statement/LeanVmGuest.lean`): the
  batching over the model's `π`, sound in the random-permutation model (`Batch/Transcript.lean`);
* `LeanVM.Guest.EndExec.guestExecution_complete_holds : GuestExecutionComplete`
  (`Guest/Statement/LeanVmGuestCompleteness.lean`): the executor runs the guest program to completion on
  the advice `Guest/Statement/LeanVmGuestProver.lean` makes from the statement and the witness, on every node
  within the deployed limits whose children the verifier accepts, unless a child's proof exhibits a
  Keccak-256 collision (`OpeningsCollide`); with `LeanVM.completeness_holds` and the executable
  prover's honesty (`LeanVM.Prover.executableScript_isHonest`,
  `LeanVM.Prover.proveRunsExecutableScript_holds`) it gives `GuestProverComplete`
  (`Guest/Statement/Corollaries.lean`), the guest's prover's proof accepted.

**The executor on the guest.** `LeanVM.Guest.EndExec.honestExecution_complete_on_accepted_children :
ExecGaps Ks Km E0 X Pro → AdviceComplete honestAdvice` (`Guest/EndExecHonest.lean`): the
executor `LeanVM.Prover.Exec.execute` runs the guest program to completion on the proofs' advice
(`LeanVM.Guest.honestAdvice`, its streams `LeanVM.Guest.Hints.honestStreams`), within `2^30` committed
cells, on every node `GuestExecutionComplete` covers unless a child's proof exhibits a Keccak-256
collision (`OpeningsCollide`), given `ExecGaps`
(`Guest/EndExec.lean`), which `execGaps` proves (`Guest/EndExecFinal.lean`: the core
route's certificates, kernel-checked, the reference run and its alignment, the hint tracks, the residuals
and the termination facts). `Guest/Statement/LeanVmGuestProver.lean`'s advice is that advice
(`LeanVM.Guest.ProverGuest.honestPushes_eq`, `EndExec.prover_guestAdvice_eq`), which gives
`guestExecution_complete_holds`.

The other theorems pinned below are steps or corollaries: the guest's batching
of its children's deferred claims (`LeanVM.Guest.Batch.children_sound`, and in the
random-permutation model `batch_rpm`, `batch_rpm_bits`, `batch_stream_sound_holds`), `decode_binds`, `guest_sound`,
`aggregate_knowledge`, the guest's completeness on the children it accepts
(`LeanVM.Guest.Budget.guest_complete_on_acceptable_children`, `AcceptableChild`,
`Guest/AcceptableChild.lean`; a node `NodeRelation` admits has such children, or a child's
proof exhibits a Keccak-256 collision, by `LeanVM.Guest.Child.acceptableChildren_or_collide`, and
an honest proof by `guest_child_complete`; a child the deployed verifier accepts has a true fresh
claim, by `LeanVM.Guest.Completeness.freshClaim_holds_of_leanVmVerifier`, from snark's
`LeanVM.verifyDeferred_of_leanVmVerifier`), the executor on honest children
(`LeanVM.Guest.EndExec.guestExecution_complete_on_honest_children`, with no collision alternative, and `guestExecution_complete_on_verified_honest_children`, the fresh claims' truth
replaced by the deployed verifier's acceptance), and the guest's completeness within its deployed budget
(`LeanVM.Guest.Budget.guest_complete`, `guest_complete_numeric`).
The batching's two-oracle random-oracle model (`LeanVM.Guest.Batch.batch_rom`, `batch_rom_bits`) is a
proof step: its theorems are not pinned here (`tests/GuestTests/Vc.lean` checks their
footprints). The build fails if their axiom footprint ever grows beyond Lean's three standard axioms. -/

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

/--
info: 'LeanVM.Guest.Completeness.freshClaim_holds_of_leanVmVerifier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanVM.Guest.Completeness.freshClaim_holds_of_leanVmVerifier

/-- **The guest's end theorems**, `Guest/Statement/Theorems.lean`, at any decoder program
`decoderProgram` meeting its specification (`Guest/DecoderProgram.lean`). That
specification has two parts. First, the program computes a decoder of executions `decoder` on every
valid execution within leanVM's limits, within its size bound and budget (`DecoderProgramSpec`).
Second, that decoder's decodings explain the public input (`DecoderExplains`). -/
theorem Guest.theorems_of_decoderSpec {decoderProgram : LeanVM.Cost.MachineProgram}
    {decoder : LeanVM.Semantics.Execution LeanVM.Guest.guestProgram →
      LeanVM.Node.SeedStatementAndWitness}
    (hspec : LeanVM.Guest.End.DecoderProgramSpec decoderProgram decoder)
    (hexplains : LeanVM.Guest.End.DecoderExplains decoder) :
    Guest.Statement.Theorems (guestWitnessDecoder := decoderProgram) where
  guestKnowledgeSoundness := LeanVM.Guest.End.guestKnowledge_of_spec hspec hexplains
  statementDigestBinds := LeanVM.Guest.Binding.digest_binds
  guestExecutionComplete := LeanVM.Guest.EndExec.guestExecution_complete_holds
  batchingSound := LeanVM.Guest.Batch.batch_sound_holds

/-- info: 'Guest.theorems_of_decoderSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Guest.theorems_of_decoderSpec

/-- **The guest's end theorems**, for a decoder program that computes `LeanVM.Guest.End.decode`
(read off the memory) within its size bound and budget on every valid execution within leanVM's
limits: that hypothesis alone (`DecoderProgramSpec`). -/
theorem Guest.theorems_hold_of_decode {decoderProgram : LeanVM.Cost.MachineProgram}
    (hspec : LeanVM.Guest.End.DecoderProgramSpec decoderProgram
      fun t ↦ LeanVM.Guest.End.decode t.memory) :
    Guest.Statement.Theorems (guestWitnessDecoder := decoderProgram) :=
  Guest.theorems_of_decoderSpec hspec LeanVM.Guest.End.decoderExplains_decode

/-- info: 'Guest.theorems_hold_of_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Guest.theorems_hold_of_decode

/-- **The guest's end theorems**, `Guest/Statement/Theorems.lean`: the guest's witness named by
the compiled decoder `LeanVM.Cost.compiledGuestWitnessDecoder`, its price within its budget
(`LeanVM.Cost.Bounds.Guest.decoderPriceWithinBudget`). -/
theorem Guest.theorems_hold :
    Guest.Statement.Theorems (guestWitnessDecoder := LeanVM.Cost.compiledGuestWitnessDecoder) :=
  Guest.theorems_hold_of_decode
    (LeanVM.Cost.decoderProgram_spec LeanVM.Cost.Bounds.Guest.decoderPriceWithinBudget)

/-- info: 'Guest.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Guest.theorems_hold

/-- info: 'LeanVM.Cost.Bounds.Guest.decoderPriceWithinBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Cost.Bounds.Guest.decoderPriceWithinBudget

/-- info: 'LeanVM.Cost.encodeValue_decoded_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Cost.encodeValue_decoded_injective

/-- The end theorems' statement, pinned: the decoder program named, no hypothesis. -/
example :
    Guest.Statement.Theorems (guestWitnessDecoder := LeanVM.Cost.compiledGuestWitnessDecoder) :=
  Guest.theorems_hold

open OracleComp in
/-- **The corollaries follow from leanVM's end theorems and the guest's**, field by field:
`aggregateSound` from `leanVmKnowledgeSoundness`, `guestKnowledgeSoundness` and
`statementDigestBinds` (an accepted proof whose extracted execution decodes, by
`guestKnowledgeSoundness`, to a statement of the accepted digest, which `statementDigestBinds`
identifies with the accepted statement or turns into a collision); `guestProverComplete` from
`guestExecutionComplete`, `leanVmCompleteness`, `executableProverHonest` and
`proveRunsExecutableScript` (the guest's prover proves the execution the executor returns with the
executable prover, its honest script compiled). -/
theorem Guest.corollaries_of_theorems
    {extractorProgram decoderProgram : LeanVM.Cost.MachineProgram}
    (hsnark : Snark.Statement.Theorems (leanVmKnowledgeExtractor := extractorProgram))
    (hguest : Guest.Statement.Theorems (guestWitnessDecoder := decoderProgram)) :
    Guest.Statement.Corollaries (leanVmKnowledgeExtractor := extractorProgram)
      (guestWitnessDecoder := decoderProgram) where
  aggregateSound := by
    intro A Q hA
    refine le_trans (prEvent_mono _ _ _ ?_) (hsnark.leanVmKnowledgeSoundness A Q hA)
    rintro ⟨prog, input, π, b, T⟩ ⟨s, hb, hprog, hpub, hs, hno⟩
    dsimp only at hprog
    subst hprog
    refine ⟨hb, ?_⟩
    rintro ⟨t, hx, hv, hl⟩
    obtain ⟨d, hdec, hd, hrel⟩ := hguest.guestKnowledgeSoundness input t hv hl
    refine hno ⟨t, d, hx, hdec, ?_⟩
    rcases hguest.statementDigestBinds _ _ _ _
        (hrel.hasBytecodeShape.trans hs.hasBytecodeShape.symm) (hd.trans hpub) with ⟨h1, h2⟩ | hc
    · exact Or.inl ⟨h1, h2, h1 ▸ h2 ▸ hrel⟩
    · exact Or.inr hc
  guestProverComplete s w hrel hlim :=
    (hguest.guestExecutionComplete s w hrel hlim).imp_left fun ⟨_, he, hv, hl, hsz⟩ _ hρ ↦
      LeanVM.Guest.EndExec.guestProve_complete he hv hl hsz hρ hsnark.leanVmCompleteness
        hsnark.executableProverHonest hsnark.proveRunsExecutableScript

/-- info: 'Guest.corollaries_of_theorems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Guest.corollaries_of_theorems

/-- **Every corollary**, `Guest/Statement/Corollaries.lean`, for the compiled extractor and
decoder programs: from `Snark.theorems_hold` and `Guest.theorems_hold`. -/
theorem Guest.corollaries_hold :
    Guest.Statement.Corollaries (leanVmKnowledgeExtractor := LeanVM.Cost.compiledKnowledgeExtractor)
      (guestWitnessDecoder := LeanVM.Cost.compiledGuestWitnessDecoder) :=
  Guest.corollaries_of_theorems Snark.theorems_hold Guest.theorems_hold

/-- info: 'Guest.corollaries_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Guest.corollaries_hold

end
