module

public import Snark.Statement.Theorems
public import Snark.Compiler.Sound
public import Snark.Compiler.Complete
public import Snark.Compiler.Paper.Sound
public import Snark.Compiler.FiatShamir.Sound
public import Snark.Compiler.FiatShamir.Complete
public import Snark.Piop.GkrSound
public import Snark.Piop.GkrComplete
public import Snark.M3.Generic.Instance

public section

/-! # The end theorems of the generic SNARK

`Snark.theorems_hold` (at the end) proves `Snark.Statement.Theorems` (`Snark/Statement/Theorems.lean`)
with no hypothesis:

* `Snark.compiledKnowledgeSound_holds` (`Snark/Compiler/Sound.lean`) and
  `Snark.compiledComplete_holds` (`Snark/Compiler/Complete.lean`): a polynomial
  IOP on one stack compiles with any sound (complete) polynomial commitment scheme to a verifier
  knowledge sound from the root (complete);
* `Snark.paperCompiledKnowledgeSound_holds` and
  `Snark.extractorsAgree_holds` (`Snark/Compiler/Paper/Sound.lean`): the same
  compilation in WHIR's round-by-round terms (Theorem 7.5, with proofs of work), for any scheme in
  WHIR's sense; and the agreement of WHIR's extractor with the scheme's on good runs;
* `Snark.genericKnowledgeSound_holds` (`Snark/Compiler/FiatShamir/Sound.lean`)
  and `Snark.genericComplete_holds` (`Snark/Compiler/FiatShamir/Complete.lean`):
  the Fiat-Shamir SNARK of a polynomial IOP and a polynomial commitment scheme is knowledge sound
  in the random-permutation model, for the straight-line extractor that reads the adversary's
  transcript, and every script that always wins its interactive run is complete.

leanVM is an instance. The two-oracle random-oracle model the proofs pass
through (`Snark/Compiler/FiatShamir/Rom/Sound.lean`:
`Snark.Argument.romKnowledgeSound`) is a proof step: its theorems are not pinned
here. The build fails if the axiom footprint ever grows beyond Lean's three standard axioms.

The generic PIOP blocks' theorems are pinned here too: the grand-product GKR over `n` trees as a claim reduction, sound (`Snark.Piop.gkrReduction_sound`, `Snark/Piop/GkrSound.lean`) and complete (`Snark.Piop.gkrReduction_complete`, `Snark/Piop/GkrComplete.lean`); and M3 over a tuple of columns, of which today's stacked relation is the reading at the stack (`Snark.M3.Generic.m3Holds_iff`, `Snark/M3/Generic/Instance.lean`). -/

/-- info: 'Snark.compiledKnowledgeSound_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.compiledKnowledgeSound_holds

/-- info: 'Snark.compiledComplete_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.compiledComplete_holds

/-- info: 'Snark.paperCompiledKnowledgeSound_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.paperCompiledKnowledgeSound_holds

/-- info: 'Snark.extractorsAgree_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.extractorsAgree_holds

/-- info: 'Snark.genericKnowledgeSound_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.genericKnowledgeSound_holds

/-- info: 'Snark.genericComplete_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.genericComplete_holds

/-- **The end theorems of the generic SNARK**, `Snark/Statement/Theorems.lean`. -/
theorem Snark.theorems_hold : Snark.Statement.Theorems where
  compiledKnowledgeSound := Snark.compiledKnowledgeSound_holds
  compiledComplete := Snark.compiledComplete_holds
  paperCompiledKnowledgeSound := Snark.paperCompiledKnowledgeSound_holds
  extractorsAgree := Snark.extractorsAgree_holds
  genericKnowledgeSound := Snark.genericKnowledgeSound_holds
  genericComplete := Snark.genericComplete_holds

/-- info: 'Snark.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.theorems_hold

/-- info: 'Snark.Piop.gkrReduction_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.Piop.gkrReduction_sound

/-- info: 'Snark.Piop.gkrReduction_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.Piop.gkrReduction_complete

/-- info: 'Snark.M3.Generic.m3Holds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.M3.Generic.m3Holds_iff

/-- The end theorems' statement, pinned: no hypothesis. -/
example : Snark.Statement.Theorems := Snark.theorems_hold

end
