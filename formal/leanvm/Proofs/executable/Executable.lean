module

public import Zkvm
public import Theory.Executable.Theorems
public import Executable.Prover.Executable
public import Executable.Prover.Complete.Rpm
public import Executable.Prover.Complete.Fixed
public import Executable.Wire.HonestProver
public import Executable.Wire.Verifier

public section

/-! # The end theorems of the executable prover

`Executable.theorems_hold` (at the end) proves `Executable.Statement.Theorems`
(`Theory/Executable/Theorems.lean`), with no hypothesis, from leanVM's end theorems
(`Zkvm.theorems_hold`, `leanvm/Proofs/zkvm/Zkvm.lean`) and the executable prover's proofs:

* `LeanVM.Prover.executableScript_isHonest` and `LeanVM.Prover.proveRunsExecutableScript_holds`
  (`Executable/Prover/Executable.lean`): the executable prover `LeanVM.Prover.prove` is an honest
  prover, its script making the specification's honest moves at the execution's witness, so
  leanVM's completeness covers it;
* `LeanVM.adaptiveCompleteness_holds` (`Executable/Prover/Complete/Rpm.lean`): leanVM is complete
  for the executable prover on a statement, execution and rate an adversary querying `π` and
  `π⁻¹` chooses (`AdaptiveCompleteness`), from `LeanVM.Rpm.adaptiveCompleteness_of_spec`
  (`leanvm/Proofs/zkvm/Zkvm/EndToEnd/Complete/Rpm.lean`);
* `LeanVM.Wire.proveWithHash_wireDecodable` (`Executable/Wire/HonestProver.lean`): the honest
  prover's proofs, with any hash, are within the wire round trip's hypotheses (`WireDecodable`,
  `leanvm/Spec/Zkvm/Wire.lean`), so `LeanVM.Wire.roundTrip` applies to them; the executable
  prover is the honest prover with Keccak-256 over its permutation
  (`LeanVM.Prover.prove_eq_withHash`);
* `LeanVM.verifyWire_sound_holds` (`Executable/Wire/Verifier.lean`): what the deployed verifier
  on a proof's files (`LeanVM.verifyWire`) accepts decodes to a program, a public input and a
  proof leanVM's verifier accepts; `leanvm-verify` compiles `verifyWire` as `LeanVM.verifyWire_eq`
  states it.

The other theorems pinned below are steps, among them adaptive completeness on any prover of a
choice (`LeanVM.completeness_of_choice`, `Executable/Prover/Complete/Fixed.lean`), which the guest's
prover's completeness reads (`apps/aggregation/Guest/Corollaries.lean`). The build fails if their axiom
footprint ever grows beyond Lean's three standard axioms. -/

example : LeanVM.IsHonest LeanVM.Prover.executableScript := LeanVM.Prover.executableScript_isHonest
example : LeanVM.ProveRunsExecutableScript := LeanVM.Prover.proveRunsExecutableScript_holds
example : LeanVM.AdaptiveCompleteness := LeanVM.adaptiveCompleteness_holds

/-- info: 'LeanVM.Prover.executableScript_isHonest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Prover.executableScript_isHonest

/-- info: 'LeanVM.Prover.proveRunsExecutableScript_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Prover.proveRunsExecutableScript_holds

/-- info: 'LeanVM.adaptiveCompleteness_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.adaptiveCompleteness_holds

/-- info: 'LeanVM.completeness_of_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.completeness_of_choice

/-- info: 'LeanVM.completeness_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.completeness_fixed

/-- info: 'LeanVM.Wire.proveWithHash_wireDecodable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Wire.proveWithHash_wireDecodable

/-- info: 'LeanVM.verifyWire_sound_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.verifyWire_sound_holds

/-- info: 'LeanVM.verifyWire_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.verifyWire_eq

/-- **The end theorems of the executable prover**, `Theory/Executable/Theorems.lean`: from
`Zkvm.theorems_hold` and the executable prover's proofs. -/
theorem Executable.theorems_hold : Executable.Statement.Theorems where
  executableProverHonest := LeanVM.Prover.executableScript_isHonest
  proveRunsExecutableScript := LeanVM.Prover.proveRunsExecutableScript_holds
  leanVmAdaptiveCompleteness := LeanVM.adaptiveCompleteness_holds
  proveWireDecodable F program input execution ρ fuel _ hp :=
    LeanVM.Wire.proveWithHash_wireDecodable
      ((LeanVM.Prover.prove_eq_withHash (m := Id) F program input execution ρ fuel).symm.trans hp)
  verifyWire_sound := LeanVM.verifyWire_sound_holds

/-- info: 'Executable.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Executable.theorems_hold

/-- The end theorems' statement, pinned: no hypothesis. -/
example : Executable.Statement.Theorems := Executable.theorems_hold

end
