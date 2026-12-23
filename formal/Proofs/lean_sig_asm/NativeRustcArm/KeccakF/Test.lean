module

import NativeRustcArm.KeccakF.Spec
public meta import Fast.NativeExperimentAxioms

/-!
# The axioms of `keccak_f`'s proof

`keccakF_spec` depends on Lean's three axioms and, in this draft, native decision axioms.
-/

/--
info: 'NativeRustcArm.keccakF_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print_experiment_axioms NativeRustcArm.keccakF_spec
