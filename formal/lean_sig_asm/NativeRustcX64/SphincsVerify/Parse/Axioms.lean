module

public import NativeRustcX64.SphincsVerify.Parse.Spec

/-! The axioms of the parse (x86-64): Lean's three only. -/

/-- info: 'NativeRustcX64.SphincsVerifyProof.Parse.parse_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcX64.SphincsVerifyProof.Parse.parse_spec
