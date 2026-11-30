module

public import Snark.Statement.Theorems
public import Snark.Compiler.Sound
public import Snark.Compiler.Complete
public import Snark.Compiler.Paper.Sound
public import Snark.Compiler.FiatShamir.Sound
public import Snark.Compiler.FiatShamir.Complete

public section

/-! # The end theorems of the generic SNARK

`Snark.theorems_hold` (at the end) proves `Snark.Statement.Theorems` (`Snark/Statement/Theorems.lean`)
with no hypothesis:

* `LeanVM.Protocol.Compiler.compiledKnowledgeSound_holds` (`Snark/Compiler/Sound.lean`) and
  `LeanVM.Protocol.Compiler.compiledComplete_holds` (`Snark/Compiler/Complete.lean`): a polynomial
  IOP on one stack compiles with any sound (complete) polynomial commitment scheme to a verifier
  knowledge sound from the root (complete);
* `LeanVM.Protocol.Compiler.paperCompiledKnowledgeSound_holds` and
  `LeanVM.Protocol.Compiler.extractorsAgree_holds` (`Snark/Compiler/Paper/Sound.lean`): the same
  compilation in WHIR's round-by-round terms (Theorem 7.5, with proofs of work), for any scheme in
  WHIR's sense; and the agreement of WHIR's extractor with the scheme's on good runs;
* `LeanVM.Protocol.Compiler.genericKnowledgeSound_holds` (`Snark/Compiler/FiatShamir/Sound.lean`)
  and `LeanVM.Protocol.Compiler.genericComplete_holds` (`Snark/Compiler/FiatShamir/Complete.lean`):
  the Fiat-Shamir SNARK of a polynomial IOP and a polynomial commitment scheme is knowledge sound
  in the random-permutation model, for the straight-line extractor that reads the adversary's
  transcript, and every script that always wins its interactive run is complete.

leanVM is an instance. The two-oracle random-oracle model the proofs pass
through (`Snark/Compiler/FiatShamir/Rom/Sound.lean`:
`LeanVM.Protocol.Compiler.Argument.romKnowledgeSound`) is a proof step: its theorems are not pinned
here. The build fails if the axiom footprint ever grows beyond Lean's three standard axioms. -/

/-- info: 'LeanVM.Protocol.Compiler.compiledKnowledgeSound_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Protocol.Compiler.compiledKnowledgeSound_holds

/-- info: 'LeanVM.Protocol.Compiler.compiledComplete_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Protocol.Compiler.compiledComplete_holds

/-- info: 'LeanVM.Protocol.Compiler.paperCompiledKnowledgeSound_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Protocol.Compiler.paperCompiledKnowledgeSound_holds

/-- info: 'LeanVM.Protocol.Compiler.extractorsAgree_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Protocol.Compiler.extractorsAgree_holds

/-- info: 'LeanVM.Protocol.Compiler.genericKnowledgeSound_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Protocol.Compiler.genericKnowledgeSound_holds

/-- info: 'LeanVM.Protocol.Compiler.genericComplete_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Protocol.Compiler.genericComplete_holds

/-- **The end theorems of the generic SNARK**, `Snark/Statement/Theorems.lean`. -/
theorem Snark.theorems_hold : Snark.Statement.Theorems where
  compiledKnowledgeSound := LeanVM.Protocol.Compiler.compiledKnowledgeSound_holds
  compiledComplete := LeanVM.Protocol.Compiler.compiledComplete_holds
  paperCompiledKnowledgeSound := LeanVM.Protocol.Compiler.paperCompiledKnowledgeSound_holds
  extractorsAgree := LeanVM.Protocol.Compiler.extractorsAgree_holds
  genericKnowledgeSound := LeanVM.Protocol.Compiler.genericKnowledgeSound_holds
  genericComplete := LeanVM.Protocol.Compiler.genericComplete_holds

/-- info: 'Snark.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Snark.theorems_hold

/-- The end theorems' statement, pinned: no hypothesis. -/
example : Snark.Statement.Theorems := Snark.theorems_hold

end
