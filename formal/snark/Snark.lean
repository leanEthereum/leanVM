module

public import Snark.Statement.Theorems
public import Snark.Compiler.Sound
public import Snark.Compiler.Complete
public import Snark.Compiler.Whir
public import Snark.Compiler.Bcs.Complete
public import Snark.Piop.GkrSound
public import Snark.Piop.GkrComplete
public import Snark.M3.Seams
public import Snark.M3.Generic.Stacked
public import Snark.Piop.Stacking
public import Snark.Piop.Sumcheck
public import Snark.Compiler.CompiledIop
public import Snark.Compiler.Bcs.Sound
public import Snark.Compiler.Bcs.SnarkIop
public import Snark.Compiler.Bcs.Batch

public section

/-! # The end theorems of the generic SNARK

`Snark.theorems_hold` (at the end) proves `Snark.Statement.Theorems` (`Snark/Statement/Theorems.lean`)
with no hypothesis, the compiled IOP and the BCS argument of the theorem chain (`formal/README.md`):

* `Snark.compiledComplete_holds` (`Snark/Compiler/Complete.lean`): a polynomial IOP on one stack
  compiles with any complete polynomial commitment scheme to a complete verifier;
* `Snark.whirCompiledKnowledgeSound_holds` and
  `Snark.extractorsAgree_holds` (`Snark/Compiler/Whir.lean`): the compilation in WHIR's
  round-by-round terms (Theorem 7.5, with proofs of work), for any scheme in WHIR's sense; and the
  agreement of WHIR's extractor with the scheme's on good runs;
* `Snark.compiledIopKnowledgeSound_holds` and `Snark.compiledIopComplete_holds`
  (`Snark/Compiler/CompiledIop.lean`): WHIR's compiler returning an IOP (`Iop`), from a linear
  Σ-IOP sound (complete) as a claim reduction;
* `Snark.extractorTransfer_holds` and `Snark.bcsKnowledgeSound_holds`
  (`Snark/Compiler/Bcs/Sound.lean`), `Snark.bcsComplete_holds`
  (`Snark/Compiler/Bcs/Complete.lean`): the BCS transformation of a round-by-round
  knowledge-sound IOP with a final cut is knowledge sound for the paper's extractor and for any
  extractor of a cut that agrees with it on good runs, with the same bound, and every script that
  always wins its interactive run is complete; `Snark.compiledBcs_complete`
  (`Snark/Compiler/CompiledIop.lean`): its instance at a compiled IOP, whose verifier commits first;
* `Snark.snarkIopKnowledgeSound_holds`, `Snark.snarkIopAgrees_holds` and
  `Snark.snarkArgumentKnowledgeSound_holds` (`Snark/Compiler/Bcs/SnarkIop.lean`): the SNARK of a
  polynomial IOP, a challenge-free announcement then the compiled IOP, is round-by-round knowledge
  sound with WHIR's extractor, any scheme ready for WHIR's compiler has its extractor agree with
  WHIR's on good runs, and so the SNARK's argument is knowledge sound for any extractor of a cut
  that returns a witness where the scheme's does.
* `Snark.bcsBatchKnowledgeSound_holds` and `Snark.snarkArgumentBatchKnowledgeSound_holds`
  (`Snark/Compiler/Bcs/Batch.lean`): both arguments are batch knowledge sound, an adversary
  outputting many proofs against one permutation and paying for their verification, at the single
  proof's bound at the calls of the adversary and its verifications; generically, any
  knowledge-soundness bound for a straight-line extractor is a batch one
  (`Snark.Argument.batchKnowledgeSound_of_knowledgeSound`), at `Q + k·V·2^30` calls for an
  adversary of `Q` calls of its own and at most `k` pairs
  (`Snark.Argument.BatchKnowledgeSound.le_of_pairs`).

leanVM is an instance. The two-oracle random-oracle model the proofs pass
through (`Snark/Compiler/Bcs/Rom.lean`:
`Snark.Argument.romKnowledgeSound`) is a proof step: its theorems are not pinned
here. The build fails if the axiom footprint ever grows beyond Lean's three standard axioms.

The generic PIOP blocks' theorems are pinned here too: stacking through a layout (`Snark.Piop.stacking_sound`, `Snark.Piop.stacking_complete`), by any lift of claims (`Snark.Piop.stackBy_sound`, `Snark.Piop.stackBy_complete`) and beside a statement (`Snark.Piop.stackBeside_sound`, `Snark.Piop.stackBeside_complete`), `Snark/Piop/Stacking.lean`; the sumcheck of a family of bounded degree (`Snark.Piop.sumcheck_sound`, `Snark.Piop.sumcheck_complete`, `Snark/Piop/Sumcheck.lean`); the grand-product GKR over `n` trees, sound (`Snark.Piop.gkrReduction_sound`, `Snark/Piop/GkrSound.lean`) and complete (`Snark.Piop.gkrReduction_complete`, `Snark/Piop/GkrComplete.lean`); and M3 over a tuple of columns, of which the relation of an oracle is the reading of its columns with its auxiliary predicate (`Snark.M3.Generic.OracleInstance.holds_iff`, `Snark/M3/Seams.lean`), the generic wire M3's core sound in every context from it, given the instance's table identities and hook specification (`Snark.M3.Generic.core_sound`, `Snark/M3/Generic/Core.lean`), and the stacked M3, the core then the derived columns' reduction, its statement's reduction beside the claims left and stacking, a linear Σ-IOP sound from the same data and the two reductions' soundness (`Snark.M3.Generic.stacked_sound`, `Snark/M3/Generic/Stacked.lean`). -/

/-- info: 'Snark.compiledComplete_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.compiledComplete_holds

/-- info: 'Snark.whirCompiledKnowledgeSound_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.whirCompiledKnowledgeSound_holds

/-- info: 'Snark.extractorsAgree_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.extractorsAgree_holds

/-- info: 'Snark.Piop.stackBy_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.Piop.stackBy_sound

/-- info: 'Snark.Piop.stackBy_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.Piop.stackBy_complete

/-- info: 'Snark.Piop.stackBeside_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.Piop.stackBeside_sound

/-- info: 'Snark.Piop.stackBeside_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.Piop.stackBeside_complete

/-- info: 'Snark.Piop.stacking_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.Piop.stacking_sound

/-- info: 'Snark.Piop.stacking_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.Piop.stacking_complete

/-- info: 'Snark.Piop.sumcheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.Piop.sumcheck_sound

/-- info: 'Snark.Piop.sumcheck_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.Piop.sumcheck_complete

/-- info: 'Snark.compiledIopKnowledgeSound_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.compiledIopKnowledgeSound_holds

/-- info: 'Snark.compiledIopComplete_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.compiledIopComplete_holds

/-- info: 'Snark.bcsKnowledgeSound_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.bcsKnowledgeSound_holds

/-- info: 'Snark.extractorTransfer_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.extractorTransfer_holds

/-- info: 'Snark.bcsComplete_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.bcsComplete_holds

/-- info: 'Snark.compiledBcs_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.compiledBcs_complete

/-- info: 'Snark.snarkIopKnowledgeSound_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.snarkIopKnowledgeSound_holds

/-- info: 'Snark.snarkIopAgrees_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.snarkIopAgrees_holds

/-- info: 'Snark.snarkArgumentKnowledgeSound_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.snarkArgumentKnowledgeSound_holds

/-- info: 'Snark.bcsBatchKnowledgeSound_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.bcsBatchKnowledgeSound_holds

/-- info: 'Snark.snarkArgumentBatchKnowledgeSound_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.snarkArgumentBatchKnowledgeSound_holds

/-- info: 'Snark.Argument.batchKnowledgeSound_of_knowledgeSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.Argument.batchKnowledgeSound_of_knowledgeSound

/-- info: 'Snark.Argument.BatchKnowledgeSound.le_of_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.Argument.BatchKnowledgeSound.le_of_pairs

/-- **The end theorems of the generic SNARK**, `Snark/Statement/Theorems.lean`. -/
theorem Snark.theorems_hold : Snark.Statement.Theorems where
  compiledComplete := Snark.compiledComplete_holds
  whirCompiledKnowledgeSound := Snark.whirCompiledKnowledgeSound_holds
  extractorsAgree := Snark.extractorsAgree_holds
  compiledIopKnowledgeSound := Snark.compiledIopKnowledgeSound_holds
  compiledIopComplete := Snark.compiledIopComplete_holds
  bcsKnowledgeSound := Snark.bcsKnowledgeSound_holds
  extractorTransfer := Snark.extractorTransfer_holds
  bcsComplete := Snark.bcsComplete_holds
  snarkIopKnowledgeSound := Snark.snarkIopKnowledgeSound_holds
  snarkIopAgrees := Snark.snarkIopAgrees_holds
  snarkArgumentKnowledgeSound := Snark.snarkArgumentKnowledgeSound_holds
  bcsBatchKnowledgeSound := Snark.bcsBatchKnowledgeSound_holds
  snarkArgumentBatchKnowledgeSound := Snark.snarkArgumentBatchKnowledgeSound_holds

/-- info: 'Snark.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.theorems_hold

/-- info: 'Snark.Piop.gkrReduction_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.Piop.gkrReduction_sound

/-- info: 'Snark.Piop.gkrReduction_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.Piop.gkrReduction_complete

/-- info: 'Snark.M3.Generic.OracleInstance.holds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.M3.Generic.OracleInstance.holds_iff

/-- info: 'Snark.M3.Generic.core_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.M3.Generic.core_sound

/-- info: 'Snark.M3.Generic.stacked_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.M3.Generic.stacked_sound

/-- The end theorems' statement, pinned: no hypothesis. -/
example : Snark.Statement.Theorems := Snark.theorems_hold

end
