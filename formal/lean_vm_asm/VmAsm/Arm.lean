module

public import VmAsm.Arm.Of
public import NativeRustcVmArm.Top.Assembly

/-!
# Root theorems for AArch64 `lean_vm_asm`

The contract of the placed `leanvm_verify` entry gives correctness, read confinement, and the
linked-ELF statement. The axiom pins cover these end theorems.
-/

public section

namespace VmAsm.Arm

open VmAsm.Statement

theorem ctxWords_eq : ctxWords = NativeVm.Entry.ctxWords := rfl

theorem workWords_eq : workWords = NativeVm.Entry.workWords := NativeVm.Entry.workWords_val.symm

/-- The placed AArch64 verifier meets its correctness and confinement statements. -/
theorem theorems_hold : VmAsm.Statement.Arm.Theorems :=
  theorems_hold_of fun hP ↦ NativeRustcVmArm.Assembly.leanvmVerify hP

/-- An accepted AArch64 linked layout satisfies the confined verifier statement. -/
theorem linkedElfVerifyConfined : VmAsm.Statement.BinaryArm.LinkedElfVerifyConfined :=
  linked_of theorems_hold

end VmAsm.Arm

/-- info: 'VmAsm.Arm.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VmAsm.Arm.theorems_hold

/-- info: 'VmAsm.Arm.verifyConfined_iff_verifyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VmAsm.Arm.verifyConfined_iff_verifyCorrect

/-- info: 'VmAsm.Arm.linkedElfVerifyConfined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VmAsm.Arm.linkedElfVerifyConfined

end
