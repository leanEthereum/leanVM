module

public import Security.LeanVm
public import Theory.Zkvm.Corollaries
public import Zkvm.Corollaries
public import Zkvm.EndToEnd.KnowledgeSoundness
public import Zkvm.EndToEnd.Instance
public import Zkvm.EndToEnd.LeanVM
public import Zkvm.EndToEnd.LeanVMRpm
public import Zkvm.EndToEnd.LeanVMSoundAS
public import Zkvm.Prover.Complete
public import Zkvm.Prover.ExecuteCompleteX
public import Zkvm.Cost.End.ExtractorFacts
public import Zkvm.Cost.Side
public import Zkvm.Verifier.Defers
public import Zkvm.ExperimentRpm
public import Pcs.Bridge.StackedWhirRbr
public import Zkvm.EndToEnd.SecurityLevel
public import Zkvm.EndToEnd.BatchSoundness
public import Zkvm.EndToEnd.Complete.Rpm
public import Zkvm.EndToEnd.Complete.Fixed

public section

/-! # The end theorems of leanVM

`Zkvm.theorems_hold` (at the end) proves `Zkvm.Statement.Theorems` (`Security/LeanVm.lean`)
for the compiled extractor `LeanVM.CostMachine.knowledgeExtractorProgram`, with no hypothesis (the
`example` after it pins the statement), and `Zkvm.corollaries_hold` the corollaries
(`Zkvm.Statement.Corollaries`, `Theory/Zkvm/Corollaries.lean`) from its fields alone
(`Zkvm.corollaries_of_theorems`, `Zkvm/Corollaries.lean`): batch knowledge soundness at the same
bound, for many statements and proofs against one permutation, the bound at the calls of the
adversary and the verifications together (`LeanVM.batchKnowledgeSoundness_of_knowledgeSoundness`,
`LeanVM.batchKnowledgeSoundness_pairs`, `Zkvm/EndToEnd/BatchSoundness.lean`): one error term for a
recursion tree, not one per node. The end theorems:

* `LeanVM.knowledgeSoundness_holds_vcv : KnowledgeSoundnessVcv transcriptExtractor`
  (`Zkvm/EndToEnd/KnowledgeSoundness.lean`): the verifier, knowledge sound for the straight-line
  extractor `transcriptExtractor`, in VCVio's model;
* the security level: knowledge soundness at `2^120` and `2^123` permutation calls, where
  `knowledgeSoundnessBound` is at most `1/2^4`, respectively below `1/2`
  (`LeanVM.knowledgeSoundnessBound_le`, `LeanVM.knowledgeSoundnessBound_lt_half`,
  `Zkvm/EndToEnd/SecurityLevel.lean`);
* `LeanVM.completeness_holds_vcv : CompletenessVcv` (`Zkvm/EndToEnd/Instance.lean`): every honest prover,
  a script the verifier program accepts against every choice of challenges, compiled by the
  Fiat-Shamir runner, is complete. The executable prover `LeanVM.Prover.prove` is such a prover:
  `executable`'s end theorems (`leanvm/Theory/Executable/Theorems.lean`).

leanVM is `LeanVM.leanVmArgument` (`Security/LeanVm.lean`), an instance of the generic Fiat-Shamir argument (`Snark.Argument`), and its knowledge soundness and completeness are the generic notions at leanVM's relation and bounds. Its seeding is valid (`LeanVM.leanVmSeeding_valid`, `Zkvm/EndToEnd/Argument.lean`). Its linear Σ-IOP `leanVmLsi` (`Zkvm/Piop/Compose.lean`) is the generic stacked M3 (`Snark.M3.Generic.stacked`) at leanISA's wire: the M3 core, the Keccak reduction, ring switching beside the claims left, then stacking, sound by the generic `Snark.M3.Generic.stacked_sound` at the leanISA instance (`leanVmLsi_sound`); and the verifier after its announced sizes (`veBody`, `Zkvm/EndToEnd/Sound/Assemble.lean`), the bus's bytecode claim checked after the opening, is the compilation with stacked WHIR of the same composition with that check deferred (`leanVmLsiD`, `Snark.compileChecked`, `veBody_eq_compile`; the scheme `Pcs/Bridge/StackedWhir.lean`, in WHIR's terms `Pcs/Bridge/StackedWhirRbr.lean`). leanVM's polynomial IOP with stacked WHIR is an IOP (`LeanVM.leanVmIop`, `Zkvm/EndToEnd/Instance.lean`); the BCS transformation of it is leanVM's argument, complete for every script that always wins (`Snark.bcsComplete_holds`, the generic SNARK's theorem). Knowledge soundness is leanVM's own: the agreement-set extractor lifts the fold rounds past the first permutation the adversary did not query, whose proofs of work are too small to make the adversary query them, which the generic extractor of a cut cannot. The two-oracle theorem for it (`LeanVM.knowledgeSoundnessRomAS`, `Zkvm/EndToEnd/LeanVMSoundAS.lean`: the random-oracle theorem on leanVM's specification, then the lifted rounds, the seed and the roots, `Zkvm/EndToEnd/Sound/`) and its transfer to the random-permutation model (`LeanVM.knowledgeSoundnessAS_holds`, `Zkvm/EndToEnd/LeanVMRpmAS.lean`) give `knowledgeSoundness_holds_vcv`.

**The two models.** The statement is over its own random-permutation model (`Rpm.Comp`, `Rpm.Pr` in `Rat`, `Security/Permutation.lean`); the proofs are in VCVio's, over the oracles of `Common/RandomPermutation.lean`, where the notions are named with the suffix `Vcv` (`Zkvm/ExperimentVcv.lean`). `Zkvm/ExperimentRpm.lean` reads the statement's forms as VCVio's (`LeanVM.knowledgeSoundness_extractorComputedBy_iff_vcv`, `LeanVM.completeness_iff_vcv`), and `Zkvm.theorems_iff_vcv` states `Zkvm.Statement.Theorems` equivalent to knowledge soundness and completeness in VCVio's model.

**The extractor.** `Zkvm.Statement.Theorems` takes the extractor as a program of the cost machine
(`Security/Snark.lean`): `LeanVM.CostMachine.knowledgeExtractorProgram`, the
agreement-set extractor written for the compiler (`Zkvm/Cost/Extractor/`, over the linear-time
replay of `Zkvm/Extraction/AgreementSet/Fast/`, equal to `transcriptExtractor`) compiled to the
machine (`Ram.compile`, `Cost/Compile.lean`). Its size is within `Cost.Machine.maxProgramSize`
(`Zkvm/Cost/End/ExtractorSize.lean`), its price within `leanVmKnowledgeExtractorBudget` on every
accepted proof of at most `2^128` permutation queries (`Zkvm/Cost/Price/Extractor/`), and the
extractor it computes there is `transcriptExtractor` (`LeanVM.Ram.End.extractorComputedBy_eq`,
`Zkvm/Cost/End/Extractor.lean`), which agrees with it on accepted proofs, so it inherits
`knowledgeSoundness_holds_vcv` (`LeanVM.Ram.knowledgeSoundness_of_agree_vcv`,
`LeanVM.CostMachine.knowledgeExtractorProgram_sound`): the agreement-set extractor's two-oracle
theorem, its transfer, then the compiled program.

The other theorems pinned below are steps: the bounds' numbers (the soundness and completeness
errors, and the compiled extractor's price and output, `LeanVM.Ram.End.extractor_total_le`,
`LeanVM.Ram.End.extractorComputedBy_eq`), and the deferring verifier: a
proof the verifier accepts, the deferring verifier accepts with exactly one claim, a true one
(`LeanVM.verifyDeferred_of_leanVmVerifier`), which the guest's completeness uses. The
build fails if their axiom footprint ever grows beyond Lean's three standard axioms. -/

example : LeanVM.KnowledgeSoundnessVcv LeanVM.transcriptExtractor :=
  LeanVM.knowledgeSoundness_holds_vcv
example : LeanVM.CompletenessVcv := LeanVM.completeness_holds_vcv

/-- info: 'LeanVM.knowledgeSoundness_holds_vcv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.knowledgeSoundness_holds_vcv

/-- info: 'LeanVM.CostMachine.knowledgeExtractorProgram_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.CostMachine.knowledgeExtractorProgram_sound

/-- info: 'LeanVM.Ram.End.extractorComputedBy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Ram.End.extractorComputedBy_eq

/-- info: 'LeanVM.Ram.End.extractor_total_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Ram.End.extractor_total_le

/-- info: 'LeanVM.Ram.knowledgeSoundness_of_agree_vcv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Ram.knowledgeSoundness_of_agree_vcv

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

/-- info: 'LeanVM.completeness_holds_vcv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.completeness_holds_vcv

/-- info: 'LeanVM.RpmVcv.completenessRpm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.RpmVcv.completenessRpm_le

/-! `LeanVM.RpmVcv.adaptiveCompleteness_of_spec` (`Zkvm/EndToEnd/Complete/Rpm.lean`): an adversary
querying `π` and `π⁻¹` chooses a statement, an execution and a rate, and a prover that is the
specification on every choice (`SpecOnChoices`) proves it; the choice is in scope and yet the
verifier rejects with probability at most `completenessBound Q`. The executable prover is such a
prover: `executable`'s `LeanVM.adaptiveCompleteness_holds`. The bound is at most `2^-256` at
`Q = 0` and below `1` for `Q ≤ 2^252` (`Zkvm/EndToEnd/Complete/Fixed.lean`). -/

/-- info: 'LeanVM.RpmVcv.adaptiveCompleteness_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.RpmVcv.adaptiveCompleteness_of_spec

/-- info: 'LeanVM.RpmVcv.completenessBound_zero_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.RpmVcv.completenessBound_zero_le

/-- info: 'LeanVM.RpmVcv.completenessBound_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.RpmVcv.completenessBound_lt_one

/-- info: 'LeanVM.keccak256_eq_rpm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.keccak256_eq_rpm

/-- info: 'LeanVM.verifyDeferredWith_of_leanVmVerifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.verifyDeferredWith_of_leanVmVerifier

/-- info: 'LeanVM.verifyDeferred_of_leanVmVerifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.verifyDeferred_of_leanVmVerifier

/-! ## The executor

`LeanVM.Prover.Exec.execute_completeX`: given an invariant keeping the cells the executor touches
below `2^κ`, the execution the executor returns (`leanvm/Proofs/isa/Isa.lean`: `execute_complete`) is valid, runs
the reference's instructions, and commits no more cells than the reference
(`Zkvm/Prover/ExecuteCompleteX.lean`). -/

/-- info: 'LeanVM.Prover.Exec.execute_completeX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Prover.Exec.execute_completeX

/-- **The end theorems from their VCVio forms**: knowledge soundness of the extractor a program
computes and completeness, read in the statement's model (`Zkvm/ExperimentRpm.lean`); the security
level is knowledge soundness at `2^120` and `2^123` calls (`Zkvm/EndToEnd/SecurityLevel.lean`). -/
theorem Zkvm.theorems_of_vcv {P : Cost.Machine.Program}
    (hks : LeanVM.KnowledgeSoundnessVcv (LeanVM.extractorComputedByVcv P))
    (hc : LeanVM.CompletenessVcv) : Zkvm.Statement.Theorems (leanVmKnowledgeExtractor := P) :=
  have hks' := LeanVM.knowledgeSoundness_extractorComputedBy hks
  { leanVmKnowledgeSoundness := hks'
    leanVmSecurityLevel :=
      ⟨fun adversary h ↦ (hks' adversary _ h).trans (LeanVM.knowledgeSoundnessBound_le le_rfl),
        fun adversary h ↦ (hks' adversary _ h).trans_lt
          (LeanVM.knowledgeSoundnessBound_lt_half le_rfl)⟩
    leanVmCompleteness := LeanVM.completeness_of_vcv hc }

/-- **The end theorems in VCVio's model**: `Zkvm.Statement.Theorems` holds exactly when knowledge
soundness of the extractor the program computes and completeness hold in VCVio's model (`*Vcv`),
the security level following from the first. This bridges the probability model only. -/
theorem Zkvm.theorems_iff_vcv (P : Cost.Machine.Program) :
    Zkvm.Statement.Theorems (leanVmKnowledgeExtractor := P) ↔
      LeanVM.KnowledgeSoundnessVcv (LeanVM.extractorComputedByVcv P) ∧ LeanVM.CompletenessVcv :=
  ⟨fun h ↦ ⟨(LeanVM.knowledgeSoundness_extractorComputedBy_iff_vcv P).1
      h.leanVmKnowledgeSoundness, LeanVM.completeness_iff_vcv.1 h.leanVmCompleteness⟩,
    fun h ↦ Zkvm.theorems_of_vcv h.1 h.2⟩

/-- info: 'Zkvm.theorems_iff_vcv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Zkvm.theorems_iff_vcv

/-- info: 'LeanVM.knowledgeSoundness_extractorComputedBy_iff_vcv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.knowledgeSoundness_extractorComputedBy_iff_vcv

/-- info: 'LeanVM.completeness_iff_vcv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.completeness_iff_vcv

/-- **The end theorems of leanVM**, `Security/LeanVm.lean`, for the compiled extractor
`LeanVM.CostMachine.knowledgeExtractorProgram`. -/
theorem Zkvm.theorems_hold :
    Zkvm.Statement.Theorems
      (leanVmKnowledgeExtractor := LeanVM.CostMachine.knowledgeExtractorProgram) :=
  Zkvm.theorems_of_vcv LeanVM.CostMachine.knowledgeExtractorProgram_sound
    LeanVM.completeness_holds_vcv

/-- info: 'Zkvm.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Zkvm.theorems_hold

/-- The end theorems' statement, pinned: the extractor program named, no hypothesis. -/
example :
    Zkvm.Statement.Theorems
      (leanVmKnowledgeExtractor := LeanVM.CostMachine.knowledgeExtractorProgram) :=
  Zkvm.theorems_hold

/-- **The corollaries of leanVM's end theorems**, `Theory/Zkvm/Corollaries.lean`, for the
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
