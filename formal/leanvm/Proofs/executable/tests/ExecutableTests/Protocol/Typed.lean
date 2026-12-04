import Executable.Prover.Executable

/-!
# The executable prover's steps, locked

Axiom locks of the executable prover's steps: it is the specification's honest prover on a valid
execution (`LeanVM.Prover.prove_eq_honestComp`, `Executable/Prover/Executable.lean`).
-/

/--
info: 'LeanVM.Prover.prove_eq_honestComp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms LeanVM.Prover.prove_eq_honestComp
