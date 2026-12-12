module

public import VmAsm.X64.Of
import all VmAsm.X64.Of
public import NativeRustcVmX64.Top.Assembly

/-!
# Root theorems for x86-64 `lean_vm_asm`

Proves `VmAsm.Statement.X64.Theorems` (`VmAsm.X64.theorems_hold`) from `leanvm_verify`'s
contract with every callee's discharged (`NativeRustcVmX64.Assembly.leanvmVerify`), the
equivalence of the confined and the full statement, and the linked-ELF statement, and pins their
axiom footprint to Lean's three standard axioms. The statement's sizes are the proofs' by `rfl`.
-/

public section

namespace VmAsm.X64

open VmAsm.Statement

theorem ctxWords_eq : ctxWords = NativeVm.Entry.ctxWords := rfl

theorem workWords_eq : workWords = NativeVm.Entry.workWords := NativeVm.Entry.workWords_val.symm

theorem leanvmStackSizeX64_eq : leanvmStackSizeX64 = NativeRustcVmX64.leanvmVerifyStack := rfl

/-- **The end theorems of the x86-64 leanVM machine-code verifier hold.** -/
theorem theorems_hold : VmAsm.Statement.X64.Theorems := by
  apply theorems_hold_of
  unfold LeanvmVerifySpec
  intro host hP
  exact @NativeRustcVmX64.Assembly.leanvmVerify host hP

/-- **Linked-ELF binary end theorem (x86-64)**: any raw ELF64 byte array that `verifyX64Elf`
accepts against `vmX64ElfSpec` satisfies, on `mkX64Host`, the conclusion of `VerifyConfined`. -/
theorem linkedElfVerifyConfined : VmAsm.Statement.BinaryX64.LinkedElfVerifyConfined :=
  linked_of theorems_hold

end VmAsm.X64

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
