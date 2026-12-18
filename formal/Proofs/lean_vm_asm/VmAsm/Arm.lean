module

public import VmAsm.Arm.Of
public import NativeRustcVmArm.Top.Assembly

/-!
# Root theorems for AArch64 `lean_vm_asm`

`NativeRustcVmArm.VmVerifier.verify_correct` and `verify_confined` prove the statement's
`VerifyCorrect` and `VerifyConfined` from the contract of the placed `leanvm_verify` entry
(`NativeRustcVmArm.Assembly.leanvmVerify`); `VmAsm.Arm.theorems_hold` collects them into
`VmAsm.Statement.Arm.Theorems`. The file also proves the linked-ELF statement. The axiom pins
cover these end theorems.
-/

public section

namespace NativeRustcVmArm.VmVerifier

/-- **The rustc-compiled leanVM verifier is correct** (AArch64). -/
theorem verify_correct : VmAsm.Statement.Arm.VerifyCorrect :=
  VmAsm.Arm.verify_correct_of fun hP ↦ NativeRustcVmArm.Assembly.leanvmVerify hP

/-- **The rustc-compiled leanVM verifier is correct with every byte outside the caller's regions, the
stack and the tables unmapped** (AArch64). Kraken gives `nonmem_load` the proposition `False`. -/
theorem verify_confined : VmAsm.Statement.Arm.VerifyConfined :=
  VmAsm.Arm.verify_confined_of verify_correct

end NativeRustcVmArm.VmVerifier

namespace VmAsm.Arm

open VmAsm.Statement

theorem ctxWords_eq : ctxWords = NativeVm.Entry.ctxWords := rfl

theorem workWords_eq : workWords = NativeVm.Entry.workWords := NativeVm.Entry.workWords_val.symm

/-- The placed AArch64 verifier meets its correctness and confinement statements. -/
theorem theorems_hold : VmAsm.Statement.Arm.Theorems where
  verifyCorrect := NativeRustcVmArm.VmVerifier.verify_correct
  verifyConfined := NativeRustcVmArm.VmVerifier.verify_confined

/-- An accepted AArch64 linked layout satisfies the confined verifier statement. -/
theorem linkedElfVerifyConfined : VmAsm.Statement.BinaryArm.LinkedElfVerifyConfined :=
  linked_of theorems_hold

/-- The linked-ELF statement's `VerifyConfinedOn` is `VerifyConfined` without its placement
hypothesis. -/
example : (∀ [NativeRustcArm.Host], VmAsm.Statement.Arm.AllPlaced →
    VmAsm.Statement.BinaryArm.VerifyConfinedOn) = VmAsm.Statement.Arm.VerifyConfined := rfl

end VmAsm.Arm

/-- info: 'NativeRustcVmArm.VmVerifier.verify_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmArm.VmVerifier.verify_correct

/-- info: 'NativeRustcVmArm.VmVerifier.verify_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmArm.VmVerifier.verify_confined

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
