module

public import NativeRustcArm.SphincsVerify.Parse.Head

/-! The axioms of the parse's head: Lean's three only. -/

/-- info: 'NativeRustcArm.SphincsVerifyProof.Parse.parseHead_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcArm.SphincsVerifyProof.Parse.parseHead_spec
