module

public import Isa.Execute.Sound
public import Isa.Execute.Complete

public section

/-! # The executor

`isa` states no end theorem; its executor's theorems, which the proof system's completeness uses
(`zkvm/Zkvm/Prover/ExecuteCompleteX.lean`: `execute_completeX`), are pinned here. The build fails if
their axiom footprint ever grows beyond Lean's three standard axioms.

`LeanVM.Prover.Exec.execute_sound`: an execution the executor `LeanVM.Prover.Exec.execute`
(`Isa/Statement/Execute.lean`) returns is a valid execution of the program on the public input,
whatever the hints and streams (`Isa/Execute/Sound.lean`). -/

/-- info: 'LeanVM.Prover.Exec.execute_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Prover.Exec.execute_sound

/-! `LeanVM.Prover.Exec.execute_complete`: against a valid execution, the executor returns an
execution of its step count whose memory is the reference's wherever it is not zero, given an
invariant of its states that satisfies the invariant rule (`Isa/Execute/Complete.lean`). -/

/-- info: 'LeanVM.Prover.Exec.execute_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Prover.Exec.execute_complete

end
