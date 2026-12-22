module

public import VmAsm.X64.Of
import all VmAsm.X64.Of
public import NativeRustcVmX64.Top.Assembly

/-!
# Root theorems for x86-64 `lean_vm_asm`

`NativeRustcVmX64.VmVerifier.verify_correct` and `verify_confined` prove the statement's
`VerifyCorrect` and `VerifyConfined` from `leanvm_verify`'s contract with every callee's discharged
(`NativeRustcVmX64.Assembly.leanvmVerify`); `VmAsm.X64.theorems_hold` collects them into
`VmAsm.Statement.X64.Theorems`. The file also proves the linked-ELF statement and pins the axiom
footprint to Lean's three standard axioms. The statement's sizes are the proofs' by `rfl`.
-/

public section

namespace NativeRustcVmX64.VmVerifier

/-- **The rustc-compiled leanVM verifier is correct** (x86-64). -/
theorem verify_correct : VmAsm.Statement.X64.VerifyCorrect :=
  VmAsm.X64.verify_correct_of fun {host} hP ↦ @NativeRustcVmX64.Assembly.leanvmVerify host hP

/-- **The rustc-compiled leanVM verifier is correct with every byte outside the caller's regions, the
stack, the tables and the GOT slots unmapped** (x86-64). Kraken gives `nonmem_load` the
proposition `False`. -/
theorem verify_confined : VmAsm.Statement.X64.VerifyConfined :=
  VmAsm.X64.verify_confined_of verify_correct

end NativeRustcVmX64.VmVerifier

namespace VmAsm.X64

open VmAsm.Statement

theorem ctxWords_eq : ctxWords = NativeVm.Entry.ctxWords := rfl

theorem workWords_eq : workWords = NativeVm.Entry.workWords := NativeVm.Entry.workWords_val.symm

theorem leanvmStackSizeX64_eq : leanvmStackSizeX64 = NativeRustcVmX64.leanvmVerifyStack := rfl

/-- **The end theorems of the x86-64 leanVM machine-code verifier hold.** -/
theorem theorems_hold : VmAsm.Statement.X64.Theorems where
  verifyCorrect := NativeRustcVmX64.VmVerifier.verify_correct
  verifyConfined := NativeRustcVmX64.VmVerifier.verify_confined

/-- **Linked-ELF binary end theorem (x86-64)**: any raw ELF64 byte array that `verifyX64Elf`
accepts against `vmX64ElfSpec` satisfies, on `mkX64Host`, the conclusion of `VerifyConfined`. -/
theorem linkedElfVerifyConfined : VmAsm.Statement.BinaryX64.LinkedElfVerifyConfined :=
  linked_of theorems_hold

/-- The linked-ELF statement's `VerifyConfinedOn` is `VerifyConfined` without its placement
hypothesis. -/
example : (∀ [Host], VmAsm.Statement.X64.AllPlaced →
    VmAsm.Statement.BinaryX64.VerifyConfinedOn) = VmAsm.Statement.X64.VerifyConfined := rfl

end VmAsm.X64

/-- info: 'NativeRustcVmX64.VmVerifier.verify_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.VmVerifier.verify_correct

/-- info: 'NativeRustcVmX64.VmVerifier.verify_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.VmVerifier.verify_confined

/-- info: 'VmAsm.X64.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VmAsm.X64.theorems_hold

/-- info: 'VmAsm.X64.verifyConfined_iff_verifyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VmAsm.X64.verifyConfined_iff_verifyCorrect

/-- info: 'VmAsm.X64.linkedElfVerifyConfined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VmAsm.X64.linkedElfVerifyConfined

end
