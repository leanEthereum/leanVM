module

public import NativeRustcVmX64.Top.Seed
public import NativeRustcVmX64.Top.Verify
public import NativeRustcVmX64.Top.Leanvm
public import NativeRustcVmX64.Top.VerifyExecution

/-!
# `verify.rs` and `leanvm_verify` on x86-64

`seed`, `verify` and `leanvm_verify` meet their contracts (`NativeRustcVmX64.Top.Seed.seed_spec`,
`NativeRustcVmX64.Top.Verify.verify_spec`, `NativeRustcVmX64.Top.Leanvm.leanvmVerify_spec`;
statements in `NativeRustcVmX64/Spec/Top.lean`), and `verify_execution` meets its contract given
its callees' (`NativeRustcVmX64.Top.VerifyExecution.verifyExecution_spec`), with Lean's three
axioms only. The end theorems are `NativeRustcVmX64/Top/Assembly.lean`'s.
-/

/--
info: 'NativeRustcVmX64.Top.Seed.seed_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NativeRustcVmX64.Top.Seed.seed_spec

/--
info: 'NativeRustcVmX64.Top.Verify.verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NativeRustcVmX64.Top.Verify.verify_spec

/--
info: 'NativeRustcVmX64.Top.Leanvm.leanvmVerify_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NativeRustcVmX64.Top.Leanvm.leanvmVerify_spec

/--
info: 'NativeRustcVmX64.Top.VerifyExecution.verifyExecution_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NativeRustcVmX64.Top.VerifyExecution.verifyExecution_spec
