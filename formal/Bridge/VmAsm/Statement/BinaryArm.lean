module

public import Bridge.VmAsm.Statement.Arm
public import Bridge.Elf.Arm.BinaryBridge

/-!
# Linked-ELF binary verification statement for the AArch64 leanVM verifier

Specifies `vmArmElfSpec` (the functions of `leanvm_verify`'s call tree, their `.rodata` tables,
`leanvm_verify` and its bindings name
not exported, and the dead labels `NativeRustcVmArm.deadLabels`) and states
`LinkedElfVerifyConfined`: for any raw ELF64 `ByteArray` that the pure Lean validator
`verifyArmElf` accepts, the constructed Kraken `Host` puts each table's label at its address in the
layout and satisfies the conclusion of `VerifyConfined`.
-/

@[expose] public section

namespace VmAsm.Statement.BinaryArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge VmAsm.Statement.Arm

/-- The name the bindings give `leanvm_verify` in their object (`bindings/proved_vm`). -/
abbrev bindingsEntryName : String := "__leanvm_proved_vm_verify"

/-- Binary ELF64 specification for AArch64 `leanvm_verify`. -/
def vmArmElfSpec : ArmElfSpec where
  codeFns := vmFunctions
  rodataSecs := NativeRustcVmArm.tableLabels.map fun l ↦ (l, tableBytes l)
  hiddenSyms := [ NativeRustcVmArm.Vm.LeanvmVerify.entryLabel, bindingsEntryName,
    "__leanvm_proved_vm_memcpy", "__leanvm_proved_vm_memset" ]
  allowExt := fun l ↦ NativeRustcVmArm.deadLabels.contains l

/-- End-to-end linked-ELF statement for AArch64: for any ELF64 byte array `elfBytes` and layout
`lay` that `verifyArmElf` accepts against `vmArmElfSpec`, the `Host` that `mkArmHost` builds from
the specification's proved programs and `lay` (at unshifted ELF virtual addresses) puts each
table's label at its address in `lay`, and satisfies the conclusion of `VerifyConfined`
(`VerifyConfinedOn`).

The statement is a layout instance of `VerifyConfined`. Its proof uses only the structural part of
acceptance (`verifyArmElf_layout`): the `Host` holds the proved programs at the addresses of `lay`,
whatever `elfBytes` holds. That the bytes of `elfBytes` decode to these programs at these
addresses, and the `.rodata` and segment checks, are executable checks of `verifyArmElfBytes`
that no theorem uses. -/
def LinkedElfVerifyConfined : Prop :=
  ∀ (elfBytes : ByteArray) (lay : ArmElfLayout)
    (hok : verifyArmElf vmArmElfSpec elfBytes lay = .ok ()),
    letI : Host := mkArmHost vmArmElfSpec lay (verifyArmElf_structuralOk hok)
    (∀ j (hj : j < NativeRustcVmArm.tableLabels.length),
      (label NativeRustcVmArm.tableLabels[j]).toBitVec =
        (Int64.ofNat (lay.rodataAddrs.getD j 0)).toBitVec) ∧
    VerifyConfinedOn

end VmAsm.Statement.BinaryArm

end
