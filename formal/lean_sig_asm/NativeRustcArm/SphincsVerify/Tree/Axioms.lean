module

public import NativeRustcArm.SphincsVerify.Tree.Spec

/-! # The tree region's axioms: Lean's three only. -/

/-- info: 'NativeRustcArm.SphincsVerifyProof.Tree.tree_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcArm.SphincsVerifyProof.Tree.tree_spec
