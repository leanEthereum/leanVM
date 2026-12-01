module

public import Zkvm
public import Guest
public import Executable.Statement.Theorems
public import Executable.Prover.Executable
public import Executable.Prover.EndChild
public import Executable.Prover.EndExec
public import Executable.Wire.HonestProver

public section

/-! # The end theorems of the executable prover

`Executable.theorems_hold` (at the end) proves `Executable.Statement.Theorems`
(`Executable/Statement/Theorems.lean`), with no hypothesis, from leanVM's end theorems
(`Zkvm.theorems_hold`, `zkvm/Zkvm.lean`), the guest's (`Guest.theorems_hold`, `guest/Guest.lean`)
and the executable prover's proofs:

* `LeanVM.Prover.executableScript_isHonest` and `LeanVM.Prover.proveRunsExecutableScript_holds`
  (`Executable/Prover/Executable.lean`): the executable prover `LeanVM.Prover.prove` is an honest
  prover, its script making the specification's honest moves at the execution's witness, so
  leanVM's completeness covers it;
* `LeanVM.Guest.EndExec.guestProve_complete` (`Executable/Prover/EndExec.lean`): where the executor
  returns the guest's execution on a node, the guest's prover proves it with the executable
  prover, so the guest's execution completeness (`guestExecutionComplete`) and leanVM's
  completeness give `GuestProverComplete`;
* `LeanVM.Wire.proveWithHash_wireDecodable` (`Executable/Wire/HonestProver.lean`): the honest
  prover's proofs, with any hash, are within the wire round trip's hypotheses (`WireDecodable`,
  `zkvm/Zkvm/Statement/Wire.lean`), so `LeanVM.Wire.roundTrip` applies to them; the executable
  prover is the honest prover with Keccak-256 over its permutation
  (`LeanVM.Prover.prove_eq_withHash`).

The other theorems pinned below are steps: an honest proof's child is acceptable
(`LeanVM.Guest.Budget.guest_child_complete`, `Executable/Prover/EndChild.lean`), so the executor
runs the guest program to completion on honest children with no collision alternative
(`LeanVM.Guest.EndExec.guestExecution_complete_on_honest_children`, and
`guestExecution_complete_on_verified_honest_children`, the fresh claims' truth replaced by the
deployed verifier's acceptance). The build fails if their axiom footprint ever grows beyond Lean's
three standard axioms. -/

example : LeanVM.IsHonest LeanVM.Prover.executableScript := LeanVM.Prover.executableScript_isHonest
example : LeanVM.ProveRunsExecutableScript := LeanVM.Prover.proveRunsExecutableScript_holds
example : LeanVM.Guest.Completeness.GuestChildComplete := LeanVM.Guest.Budget.guest_child_complete

/-- info: 'LeanVM.Prover.executableScript_isHonest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Prover.executableScript_isHonest

/-- info: 'LeanVM.Prover.proveRunsExecutableScript_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Prover.proveRunsExecutableScript_holds

/-- info: 'LeanVM.Guest.EndExec.guestProve_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.EndExec.guestProve_complete

/-- info: 'LeanVM.Wire.proveWithHash_wireDecodable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Wire.proveWithHash_wireDecodable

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

/-- **The end theorems of the executable prover**, `Executable/Statement/Theorems.lean`: from
`Zkvm.theorems_hold`, `Guest.theorems_hold` and the executable prover's proofs. -/
theorem Executable.theorems_hold : Executable.Statement.Theorems where
  executableProverHonest := LeanVM.Prover.executableScript_isHonest
  proveRunsExecutableScript := LeanVM.Prover.proveRunsExecutableScript_holds
  guestProverComplete s w hrel hlim :=
    (Guest.theorems_hold.guestExecutionComplete s w hrel hlim).imp_left
      fun ⟨_, he, hv, hl, hsz⟩ _ hρ ↦
        LeanVM.Guest.EndExec.guestProve_complete he hv hl hsz hρ
          Zkvm.theorems_hold.leanVmCompleteness LeanVM.Prover.executableScript_isHonest
          LeanVM.Prover.proveRunsExecutableScript_holds
  proveWireDecodable F program input execution ρ fuel _ hp :=
    LeanVM.Wire.proveWithHash_wireDecodable
      ((LeanVM.Prover.prove_eq_withHash (m := Id) F program input execution ρ fuel).symm.trans hp)

/-- info: 'Executable.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Executable.theorems_hold

/-- The end theorems' statement, pinned: no hypothesis. -/
example : Executable.Statement.Theorems := Executable.theorems_hold

end
