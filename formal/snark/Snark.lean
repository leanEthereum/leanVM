module

public import Snark.Statement.Theorems
public import Snark.EndToEnd.KnowledgeSoundness
public import Snark.EndToEnd.LeanVM
public import Snark.EndToEnd.LeanVMRpm
public import Snark.EndToEnd.LeanVMSoundAS
public import Snark.Prover.Complete
public import Snark.Prover.ExecuteCompleteX
public import Snark.Cost.End.ExtractorFacts
public import Snark.Verifier.Defers
public import Snark.Wire.OneEncoding
public import Snark.Wire.Honest
public import Snark.Compiler.Sound
public import Snark.Compiler.Complete
public import Snark.Compiler.Paper.Sound
public import Snark.PcsBridge.StackedWhirPaper
public import Snark.Compiler.FiatShamir.Sound
public import Snark.Compiler.FiatShamir.Complete

public section

/-! # The end theorems of leanVM

`Snark.theorems_hold` (at the end) proves `Snark.Statement.Theorems` (`Snark/Statement/Theorems.lean`)
for the compiled extractor `LeanVM.CostMachine.knowledgeExtractorProgram`, with no hypothesis (the
`example` after it pins the statement):

* `LeanVM.knowledgeSoundness_holds : KnowledgeSoundness transcriptExtractor`
  (`Snark/EndToEnd/KnowledgeSoundness.lean`): the verifier, knowledge sound for the straight-line
  extractor `transcriptExtractor`;
* `LeanVM.completeness_holds : Completeness` (`Snark/Prover/Complete.lean`): every honest prover,
  a script the verifier program accepts against every choice of challenges, compiled by the
  Fiat-Shamir runner, is complete;
* `LeanVM.Prover.executableScript_isHonest` and `LeanVM.Prover.proveRunsExecutableScript_holds`
  (`Snark/Prover/Complete.lean`): the executable prover `LeanVM.Prover.prove` is such a prover,
  its script making the specification's honest moves at the execution's witness;
* `LeanVM.Protocol.Compiler.compiledKnowledgeSound_holds` (`Snark/Compiler/Sound.lean`) and
  `LeanVM.Protocol.Compiler.compiledComplete_holds` (`Snark/Compiler/Complete.lean`): a polynomial
  IOP on one stack compiles with any sound (complete) polynomial commitment scheme to a verifier
  knowledge sound from the root (complete); leanVM's verifier after its announced sizes is the
  compilation of its reduction with stacked WHIR (`Snark/EndToEnd/Sound/Assemble.lean`,
  `veBody_eq_compile`, `Snark/PcsBridge/StackedWhir.lean`).
* `LeanVM.Protocol.Compiler.paperCompiledKnowledgeSound_holds` and
  `LeanVM.Protocol.Compiler.extractorsAgree_holds` (`Snark/Compiler/Paper/Sound.lean`): the same
  compilation in WHIR's round-by-round terms (Theorem 7.5, with proofs of work), for any scheme in
  WHIR's sense, stacked WHIR one (`Snark/PcsBridge/StackedWhirPaper.lean`); and the agreement of
  WHIR's extractor with the scheme's on good runs.
* `LeanVM.Protocol.Compiler.genericKnowledgeSound_holds` (`Snark/Compiler/FiatShamir/Sound.lean`)
  and `LeanVM.Protocol.Compiler.genericComplete_holds` (`Snark/Compiler/FiatShamir/Complete.lean`):
  the Fiat-Shamir SNARK of a polynomial IOP and a polynomial commitment scheme is knowledge sound
  in the random-permutation model, for the straight-line extractor that reads the adversary's
  transcript, and every script that always wins its interactive run is complete; leanVM's
  knowledge soundness and completeness are their instances (`Snark/EndToEnd/Instance.lean`,
  `Snark/Prover/Complete.lean`).

**The extractor.** `Snark.Statement.Theorems` takes the extractor as a program of the cost machine
(`Snark/Statement/CostMachine.lean`): `LeanVM.CostMachine.knowledgeExtractorProgram`, the
agreement-set extractor written for the compiler (`Snark/Cost/Extractor/`, over the linear-time
replay of `Snark/Extraction/AgreementSet/Fast/`, equal to `transcriptExtractor`) compiled to the
machine (`Ram.compile`, `Cost/Compile.lean`). Its size is within `leanVmKnowledgeExtractorSizeBound`
(`Snark/Cost/End/ExtractorSize.lean`), its price within `leanVmKnowledgeExtractorBudget` on every
accepted proof of at most `2^128` permutation queries (`Snark/Cost/Price/Extractor/`), and the
extractor it computes there is `transcriptExtractor` (`LeanVM.Ram.End.extractorComputedBy_eq`,
`Snark/Cost/End/Extractor.lean`), which agrees with it on accepted proofs, so it inherits
`knowledgeSoundness_holds` (`LeanVM.Ram.knowledgeSoundness_of_agree`,
`LeanVM.CostMachine.knowledgeExtractorProgram_sound`): generic Fiat-Shamir theorem, then leanVM's
instance, then the compiled program.

The other theorems pinned below are steps: the bounds' numbers (the soundness and completeness
errors, and the compiled extractor's price and output, `LeanVM.Ram.End.extractor_total_le`,
`LeanVM.Ram.End.extractorComputedBy_eq`), and the deferring verifier: a
proof the verifier accepts, the deferring verifier accepts with exactly one claim, a true one
(`LeanVM.verifyDeferred_of_leanVmVerifier`), which the guest's completeness uses. The two-oracle
random-oracle model the proofs pass through (`Snark/Compiler/FiatShamir/Rom/Sound.lean`:
`LeanVM.Protocol.Compiler.Argument.romKnowledgeSound`; `Snark/FiatShamir/Rom/Statement.lean`:
`LeanVM.completenessRom_holds`) is a proof step: its theorems are not pinned here
(`guest/tests/GuestTests/Protocol/Typed.lean` checks `completenessRom_holds`'s footprint). The
build fails if their axiom footprint ever grows beyond Lean's three standard axioms. -/

example : LeanVM.KnowledgeSoundness LeanVM.transcriptExtractor := LeanVM.knowledgeSoundness_holds
example : LeanVM.Completeness := LeanVM.completeness_holds
example : LeanVM.IsHonest LeanVM.Prover.executableScript := LeanVM.Prover.executableScript_isHonest
example : LeanVM.ProveRunsExecutableScript := LeanVM.Prover.proveRunsExecutableScript_holds

/-- info: 'LeanVM.knowledgeSoundness_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.knowledgeSoundness_holds

/-- info: 'LeanVM.CostMachine.knowledgeExtractorProgram_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.CostMachine.knowledgeExtractorProgram_sound

/-- info: 'LeanVM.Ram.End.extractorComputedBy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Ram.End.extractorComputedBy_eq

/-- info: 'LeanVM.Ram.End.extractor_total_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Ram.End.extractor_total_le

/-- info: 'LeanVM.Ram.knowledgeSoundness_of_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Ram.knowledgeSoundness_of_agree

/-- info: 'LeanVM.soundnessRpmAS_le_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.soundnessRpmAS_le_statement

/-- info: 'LeanVM.completenessError_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.completenessError_le

/-- info: 'LeanVM.completeness_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.completeness_holds

/-- info: 'LeanVM.Prover.executableScript_isHonest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Prover.executableScript_isHonest

/-- info: 'LeanVM.Prover.proveRunsExecutableScript_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Prover.proveRunsExecutableScript_holds

/-- info: 'LeanVM.Rpm.completenessRpm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Rpm.completenessRpm_le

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

`LeanVM.Prover.Exec.execute_completeX`: given an invariant keeping the cells the executor touches
below `2^κ`, the execution the executor returns (`isa/Isa.lean`: `execute_complete`) is valid, runs
the reference's instructions, and commits no more cells than the reference
(`Snark/Prover/ExecuteCompleteX.lean`). -/

/-- info: 'LeanVM.Prover.Exec.execute_completeX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Prover.Exec.execute_completeX

/-- **The end theorems of leanVM**, `Snark/Statement/Theorems.lean`, for the compiled extractor
`LeanVM.CostMachine.knowledgeExtractorProgram`. -/
theorem Snark.theorems_hold :
    Snark.Statement.Theorems
      (leanVmKnowledgeExtractor := LeanVM.CostMachine.knowledgeExtractorProgram) where
  leanVmKnowledgeSoundness := LeanVM.CostMachine.knowledgeExtractorProgram_sound
  leanVmCompleteness := LeanVM.completeness_holds
  executableProverHonest := LeanVM.Prover.executableScript_isHonest
  proveRunsExecutableScript := LeanVM.Prover.proveRunsExecutableScript_holds
  compiledKnowledgeSound := LeanVM.Protocol.Compiler.compiledKnowledgeSound_holds
  compiledComplete := LeanVM.Protocol.Compiler.compiledComplete_holds
  paperCompiledKnowledgeSound := LeanVM.Protocol.Compiler.paperCompiledKnowledgeSound_holds
  extractorsAgree := LeanVM.Protocol.Compiler.extractorsAgree_holds
  genericKnowledgeSound := LeanVM.Protocol.Compiler.genericKnowledgeSound_holds
  genericComplete := LeanVM.Protocol.Compiler.genericComplete_holds

/-- info: 'Snark.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.theorems_hold

/-- The end theorems' statement, pinned: the extractor program named, no hypothesis. -/
example :
    Snark.Statement.Theorems
      (leanVmKnowledgeExtractor := LeanVM.CostMachine.knowledgeExtractorProgram) :=
  Snark.theorems_hold

end
