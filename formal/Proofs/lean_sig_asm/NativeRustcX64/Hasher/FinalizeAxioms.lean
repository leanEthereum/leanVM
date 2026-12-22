module

public import NativeRustcX64.Hasher.Finalize
public meta import Fast.NativeExperimentAxioms

/-!
# The axioms of `Hasher::finalize`'s x86-64 proof

Lean's three, after excluding native decision axioms in this draft.
-/

/--
info: 'NativeRustcX64.Hasher.Finalize.finalize_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print_experiment_axioms NativeRustcX64.Hasher.Finalize.finalize_spec
