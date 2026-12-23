module

public import NativeRustcArm.Hasher.Update
public import NativeRustcArm.Hasher.Finalize
public meta import Fast.NativeExperimentAxioms

/-!
# The axioms of `Hasher::update`'s and `Hasher::finalize`'s proofs

Lean's three and, in this draft, native decision axioms.
-/

/--
info: 'NativeRustcArm.Hasher.Update.update_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print_experiment_axioms NativeRustcArm.Hasher.Update.update_spec

/--
info: 'NativeRustcArm.Hasher.Finalize.finalize_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print_experiment_axioms NativeRustcArm.Hasher.Finalize.finalize_spec
