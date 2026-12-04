module

public import Zkvm.Statement.Theorems
public import Zkvm.Statement.Corollaries
public import Zkvm.Corollaries
public import Zkvm.EndToEnd.KnowledgeSoundness
public import Zkvm.EndToEnd.Instance
public import Zkvm.EndToEnd.LeanVM
public import Zkvm.EndToEnd.LeanVMRpm
public import Zkvm.EndToEnd.LeanVMSoundAS
public import Zkvm.Prover.Complete
public import Zkvm.Prover.ExecuteCompleteX
public import Zkvm.Cost.End.ExtractorFacts
public import Zkvm.Verifier.Defers
public import Zkvm.Wire.OneEncoding
public import Zkvm.Wire.Honest
public import Pcs.Bridge.StackedWhirRbr
public import Zkvm.EndToEnd.SecurityLevel
public import Zkvm.EndToEnd.BatchSoundness
public import Zkvm.EndToEnd.Complete.Rpm
public import Zkvm.EndToEnd.Complete.Fixed

public section

/-! # The end theorems of leanVM

`Zkvm.theorems_hold` (at the end) proves `Zkvm.Statement.Theorems` (`Zkvm/Statement/Theorems.lean`)
for the compiled extractor `LeanVM.CostMachine.knowledgeExtractorProgram`, with no hypothesis (the
`example` after it pins the statement), and `Zkvm.corollaries_hold` the corollaries
(`Zkvm.Statement.Corollaries`, `Zkvm/Statement/Corollaries.lean`) from its fields alone
(`Zkvm.corollaries_of_theorems`, `Zkvm/Corollaries.lean`): batch knowledge soundness at the same
bound, for many statements and proofs against one permutation, the bound at the calls of the
adversary and the verifications together (`LeanVM.batchKnowledgeSoundness_of_knowledgeSoundness`,
`LeanVM.batchKnowledgeSoundness_pairs`, `Zkvm/EndToEnd/BatchSoundness.lean`): one error term for a
recursion tree, not one per node. The end theorems:

* `LeanVM.knowledgeSoundness_holds : KnowledgeSoundness transcriptExtractor`
  (`Zkvm/EndToEnd/KnowledgeSoundness.lean`): the verifier, knowledge sound for the straight-line
  extractor `transcriptExtractor`;
* the security level: knowledge soundness at `2^120` and `2^123` permutation calls, where
  `knowledgeSoundnessBound` is at most `2^-4`, respectively below `1/2`
  (`LeanVM.knowledgeSoundnessBound_le`, `LeanVM.knowledgeSoundnessBound_lt_half`,
  `Zkvm/EndToEnd/SecurityLevel.lean`);
* `LeanVM.completeness_holds : Completeness` (`Zkvm/EndToEnd/Instance.lean`): every honest prover,
  a script the verifier program accepts against every choice of challenges, compiled by the
  Fiat-Shamir runner, is complete. The executable prover `LeanVM.Prover.prove` is such a prover:
  `executable`'s end theorems (`executable/Executable/Statement/Theorems.lean`).

leanVM is `LeanVM.leanVmArgument` (`Zkvm/Statement/LeanVm.lean`), an instance of the generic Fiat-Shamir argument (`Snark.Argument`), and its knowledge soundness and completeness are the generic notions at leanVM's relation and bounds. Its seeding is valid (`LeanVM.leanVmSeeding_valid`, `Zkvm/EndToEnd/Argument.lean`). Its linear Σ-IOP `leanVmLsi` (`Zkvm/Piop/Compose.lean`) is the generic stacked M3 (`Snark.M3.Generic.stacked`) at leanISA's wire: the M3 core, the Keccak reduction, ring switching beside the claims left, then stacking, sound by the generic `Snark.M3.Generic.stacked_sound` at the leanISA instance (`leanVmLsi_sound`); and the verifier after its announced sizes (`veBody`, `Zkvm/EndToEnd/Sound/Assemble.lean`) is its compilation with stacked WHIR (`veBody_eq_compile`; the scheme `Pcs/Bridge/StackedWhir.lean`, in WHIR's terms `Pcs/Bridge/StackedWhirRbr.lean`). The chain (`Zkvm/EndToEnd/Instance.lean`, the leanVM step of `formal/README.md`'s theorem chain): leanVM's polynomial IOP with stacked WHIR is an IOP (`LeanVM.leanVmIop`); the BCS transformation of it is leanVM's argument; it is knowledge sound for the extractor of leanVM's cut before the final query (`Snark.snarkArgumentKnowledgeSound_holds`) and complete for every script that always wins (`Snark.bcsComplete_holds`), the generic SNARK's theorems (`snark/Snark.lean`, `Snark.theorems_hold`).

**The extractor.** `Zkvm.Statement.Theorems` takes the extractor as a program of the cost machine
(`Zkvm/Statement/CostMachine.lean`): `LeanVM.CostMachine.knowledgeExtractorProgram`, the
agreement-set extractor written for the compiler (`Zkvm/Cost/Extractor/`, over the linear-time
replay of `Zkvm/Extraction/AgreementSet/Fast/`, equal to `transcriptExtractor`) compiled to the
machine (`Ram.compile`, `Cost/Compile.lean`). Its size is within `leanVmKnowledgeExtractorSizeBound`
(`Zkvm/Cost/End/ExtractorSize.lean`), its price within `leanVmKnowledgeExtractorBudget` on every
accepted proof of at most `2^128` permutation queries (`Zkvm/Cost/Price/Extractor/`), and the
extractor it computes there is `transcriptExtractor` (`LeanVM.Ram.End.extractorComputedBy_eq`,
`Zkvm/Cost/End/Extractor.lean`), which agrees with it on accepted proofs, so it inherits
`knowledgeSoundness_holds` (`LeanVM.Ram.knowledgeSoundness_of_agree`,
`LeanVM.CostMachine.knowledgeExtractorProgram_sound`): the BCS transformation's theorem, then
leanVM's instance, then the compiled program.

The other theorems pinned below are steps: the bounds' numbers (the soundness and completeness
errors, and the compiled extractor's price and output, `LeanVM.Ram.End.extractor_total_le`,
`LeanVM.Ram.End.extractorComputedBy_eq`), and the deferring verifier: a
proof the verifier accepts, the deferring verifier accepts with exactly one claim, a true one
(`LeanVM.verifyDeferred_of_leanVmVerifier`), which the guest's completeness uses. The
build fails if their axiom footprint ever grows beyond Lean's three standard axioms. -/

example : LeanVM.KnowledgeSoundness LeanVM.transcriptExtractor := LeanVM.knowledgeSoundness_holds
example : LeanVM.Completeness := LeanVM.completeness_holds

/-- info: 'LeanVM.knowledgeSoundness_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.knowledgeSoundness_holds

/-- info: 'LeanVM.CostMachine.knowledgeExtractorProgram_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.CostMachine.knowledgeExtractorProgram_sound

/-- info: 'LeanVM.Ram.End.extractorComputedBy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Ram.End.extractorComputedBy_eq

/-- info: 'LeanVM.Ram.End.extractor_total_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Ram.End.extractor_total_le

/-- info: 'LeanVM.Ram.knowledgeSoundness_of_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Ram.knowledgeSoundness_of_agree

/-- info: 'LeanVM.soundnessRpmAS_le_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.soundnessRpmAS_le_statement

/-- info: 'LeanVM.knowledgeSoundnessBound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.knowledgeSoundnessBound_le

/-- info: 'LeanVM.knowledgeSoundnessBound_lt_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.knowledgeSoundnessBound_lt_half

/-- info: 'LeanVM.batchKnowledgeSoundness_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.batchKnowledgeSoundness_pairs

/-- info: 'LeanVM.completenessError_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.completenessError_le

/-- info: 'LeanVM.completeness_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.completeness_holds

/-- info: 'LeanVM.Rpm.completenessRpm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Rpm.completenessRpm_le

/-! `LeanVM.Rpm.adaptiveCompleteness_of_spec` (`Zkvm/EndToEnd/Complete/Rpm.lean`): an adversary
querying `π` and `π⁻¹` chooses a statement, an execution and a rate, and a prover that is the
specification on every choice (`SpecOnChoices`) proves it; the choice is in scope and yet the
verifier rejects with probability at most `completenessBound Q`. The executable prover is such a
prover: `executable`'s `LeanVM.adaptiveCompleteness_holds`. The bound is at most `2^-256` at
`Q = 0` and below `1` for `Q ≤ 2^252` (`Zkvm/EndToEnd/Complete/Fixed.lean`). -/

/-- info: 'LeanVM.Rpm.adaptiveCompleteness_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Rpm.adaptiveCompleteness_of_spec

/-- info: 'LeanVM.Rpm.completenessBound_zero_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Rpm.completenessBound_zero_le

/-- info: 'LeanVM.Rpm.completenessBound_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Rpm.completenessBound_lt_one

/-- info: 'LeanVM.keccak256_eq_rpm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.keccak256_eq_rpm

/-- info: 'LeanVM.verifyDeferredWith_of_leanVmVerifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.verifyDeferredWith_of_leanVmVerifier

/-- info: 'LeanVM.verifyDeferred_of_leanVmVerifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.verifyDeferred_of_leanVmVerifier

/-! ## The proof on the wire

The end theorems are about structured proofs; the wire encoding is a compression layer
(`Proof.toBytes`, `Zkvm/Wire/Encoding.lean`, and `Proof.fromBytes`, `Zkvm/Statement/Wire.lean`, transcriptions of leanVM's
`crates/verifier/src/wire.rs`). It is lossless on honest proofs and the only encoding of its
proof:

* `LeanVM.Wire.roundTrip : RoundTripStatement`: a proof whose phases one Merkle tree each opens,
  within the decoding's bounds (`WireDecodable`, `Zkvm/Statement/Wire.lean`), decodes from its
  encoding; the executable prover's proofs are such proofs (`executable`'s end theorems);
* `LeanVM.Wire.oneEncoding : OneEncodingStatement`: bytes that decode to a proof are its encoding.

That `Proof.toBytes` and `Proof.fromBytes` are the Rust's is test evidence (`scripts/wire-diff.py`).
The pruning idea and its formalization on leanerVM's main branch are scaraven's
(https://github.com/scaraven). -/

/-- info: 'LeanVM.Wire.roundTrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Wire.roundTrip

/-- info: 'LeanVM.Wire.oneEncoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Wire.oneEncoding

/-! ## The executor

`LeanVM.Prover.Exec.execute_completeX`: given an invariant keeping the cells the executor touches
below `2^κ`, the execution the executor returns (`isa/Isa.lean`: `execute_complete`) is valid, runs
the reference's instructions, and commits no more cells than the reference
(`Zkvm/Prover/ExecuteCompleteX.lean`). -/

/-- info: 'LeanVM.Prover.Exec.execute_completeX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Prover.Exec.execute_completeX

/-- **The end theorems of leanVM**, `Zkvm/Statement/Theorems.lean`, for the compiled extractor
`LeanVM.CostMachine.knowledgeExtractorProgram`. -/
theorem Zkvm.theorems_hold :
    Zkvm.Statement.Theorems
      (leanVmKnowledgeExtractor := LeanVM.CostMachine.knowledgeExtractorProgram) where
  leanVmKnowledgeSoundness := LeanVM.CostMachine.knowledgeExtractorProgram_sound
  leanVmSecurityLevel :=
    ⟨fun adversary h ↦ (LeanVM.CostMachine.knowledgeExtractorProgram_sound adversary _ h).trans
        (LeanVM.knowledgeSoundnessBound_le le_rfl),
      fun adversary h ↦ (LeanVM.CostMachine.knowledgeExtractorProgram_sound adversary _ h).trans_lt
        (LeanVM.knowledgeSoundnessBound_lt_half le_rfl)⟩
  leanVmCompleteness := LeanVM.completeness_holds

/-- info: 'Zkvm.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Zkvm.theorems_hold

/-- The end theorems' statement, pinned: the extractor program named, no hypothesis. -/
example :
    Zkvm.Statement.Theorems
      (leanVmKnowledgeExtractor := LeanVM.CostMachine.knowledgeExtractorProgram) :=
  Zkvm.theorems_hold

/-- **The corollaries of leanVM's end theorems**, `Zkvm/Statement/Corollaries.lean`, for the
compiled extractor: from `Zkvm.theorems_hold`. -/
theorem Zkvm.corollaries_hold :
    Zkvm.Statement.Corollaries
      (leanVmKnowledgeExtractor := LeanVM.CostMachine.knowledgeExtractorProgram) :=
  Zkvm.corollaries_of_theorems Zkvm.theorems_hold

/-- info: 'Zkvm.corollaries_of_theorems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Zkvm.corollaries_of_theorems

/-- info: 'Zkvm.corollaries_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Zkvm.corollaries_hold

end
