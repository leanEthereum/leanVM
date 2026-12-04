module

public import Isa.Execute.Sound
public import Isa.Execute.Complete

public section

/-! # The executor

`isa` states no end theorem; its executor's theorems, which the proof system's completeness uses
(`leanvm/Proofs/zkvm/Zkvm.lean`: `execute_completeX`), are pinned here. The build fails if their axiom footprint
ever grows beyond Lean's three standard axioms.

`LeanVM.Prover.Exec.execute_sound`: an execution the executor `LeanVM.Prover.Exec.execute`
(`Spec/Isa/Execute.lean`) returns is a valid execution of the program on the public input,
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

end
