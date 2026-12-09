module

public import NativeRustc.Keccak.Hasher

/-!
# The shared byte models' axioms

`Hasher`'s byte model (`holds_update`, `finalize_eq`) depends only on Lean's three standard axioms.
-/

/-- info: 'NativeRustc.Keccak.holds_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustc.Keccak.holds_update

/-- info: 'NativeRustc.Keccak.finalize_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustc.Keccak.finalize_eq
