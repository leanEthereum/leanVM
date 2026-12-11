module

public import NativeRustcX64.SphincsVerify.Tree.Spec

/-! # The tree region's axioms (x86-64): Lean's three only. -/

/-- info: 'NativeRustcX64.SphincsVerifyProof.Tree.tree_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcX64.SphincsVerifyProof.Tree.tree_spec
