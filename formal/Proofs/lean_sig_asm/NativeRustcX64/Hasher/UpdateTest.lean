module

import NativeRustcX64.Hasher.Update
public meta import Fast.NativeExperimentAxioms

/-!
# The axioms of `Hasher::update`'s proof (x86-64)

`update_spec` depends on Lean's three axioms and, in this draft, native decision axioms.
-/

/--
info: 'NativeRustcX64.Hasher.Update.update_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print_experiment_axioms NativeRustcX64.Hasher.Update.update_spec
