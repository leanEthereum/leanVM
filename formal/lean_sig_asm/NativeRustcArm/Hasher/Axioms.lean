module

public import NativeRustcArm.Hasher.Update
public import NativeRustcArm.Hasher.Finalize
public import NativeRustcArm.Hasher.Hash

/-!
# The axioms of `Hasher::update`'s, `Hasher::finalize`'s and `keccak256::hash`'s proofs

Lean's three.
-/

/--
info: 'NativeRustcArm.Hasher.Update.update_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NativeRustcArm.Hasher.Update.update_spec

/--
info: 'NativeRustcArm.Hasher.Finalize.finalize_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NativeRustcArm.Hasher.Finalize.finalize_spec

/--
info: 'NativeRustcArm.Hasher.Hash.hash_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NativeRustcArm.Hasher.Hash.hash_spec
