module

public import NativeRustcX64.Hasher.Hash

/-!
# The axioms of `keccak256::hash`'s x86-64 proof

Lean's three.
-/

/--
info: 'NativeRustcX64.Hasher.Hash.hash_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NativeRustcX64.Hasher.Hash.hash_spec
