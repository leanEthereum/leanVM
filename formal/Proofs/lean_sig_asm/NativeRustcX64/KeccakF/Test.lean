module

import NativeRustcX64.KeccakF.Spec
public meta import Fast.NativeExperimentAxioms

/-!
# The axioms of `keccak_f`'s proof (x86-64)

`keccakF_spec` depends on Lean's three axioms and, in this draft, native decision axioms.
-/

/--
info: 'NativeRustcX64.keccakF_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print_experiment_axioms NativeRustcX64.keccakF_spec
