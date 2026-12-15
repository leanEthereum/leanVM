module

public import Bridge.VmAsm.Statement.X64
public import Bridge.Elf.X64.BinaryBridge

/-!
# Linked-ELF binary verification statement for the x86-64 leanVM verifier

Specifies `vmX64ElfSpec` (the 130 proved functions of `leanvm_verify`'s call tree, the 17 `.rodata`
tables, the RELRO-protected `memcpy` and `memset` GOT slots, `leanvm_verify` and its bindings name
not exported, and the dead labels `NativeRustcVmX64.deadLabels`) and states
`LinkedElfVerifyConfined`: for any raw ELF64 `ByteArray` that the pure Lean validator
`verifyX64Elf` accepts, the constructed Kraken `Host` puts each table's label at its address in the
layout and satisfies the conclusion of `VerifyConfined`.
-/

@[expose] public section

namespace VmAsm.Statement.BinaryX64

open NativeRustc NativeRustcX64 NativeRustcX64.BinaryBridge VmAsm.Statement.X64

/-- The name the bindings give `leanvm_verify` in their object (`bindings/proved_vm`). -/
abbrev bindingsEntryName : String := "__leanvm_proved_vm_verify"

/-- Binary ELF64 specification for x86-64 `leanvm_verify`. -/
def vmX64ElfSpec : X64ElfSpec where
  codeFns := vmFunctions
  rodataSecs := NativeRustcVmX64.tableLabels.map fun l ↦ (l, tableBytes l)
  gotSyms := [ NativeRustcVmX64.Vm.Memcpy.entryLabel, NativeRustcVmX64.Vm.Memset.entryLabel ]
  hiddenSyms := [ NativeRustcVmX64.Vm.LeanvmVerify.entryLabel, bindingsEntryName,
    "__leanvm_proved_vm_memcpy", "__leanvm_proved_vm_memset" ]
  allowExt := fun l ↦ NativeRustcVmX64.deadLabels.contains l

/-- End-to-end linked-ELF statement for x86-64: for any ELF64 byte array `elfBytes` and layout
`lay` that `verifyX64Elf` accepts against `vmX64ElfSpec`, the `Host` that `mkX64Host` builds from
the specification's proved programs and `lay` (at unshifted ELF virtual addresses) puts each
table's label at its address in `lay`, and satisfies the conclusion of `VerifyConfined`
(`VerifyConfinedOn`).

The statement is a layout instance of `VerifyConfined`. Its proof uses only the structural part of
acceptance (`verifyX64Elf_layout`): the `Host` holds the proved programs at the addresses of `lay`,
whatever `elfBytes` holds. That the bytes of `elfBytes` decode to these programs at these
addresses, and the `.rodata`, GOT and segment checks, are executable checks of `verifyX64ElfBytes`
that no theorem uses. -/
def LinkedElfVerifyConfined : Prop :=
  ∀ (elfBytes : ByteArray) (lay : X64ElfLayout)
    (hok : verifyX64Elf vmX64ElfSpec elfBytes lay = .ok ()),
    letI : Host := mkX64Host vmX64ElfSpec lay (verifyX64Elf_structuralOk hok)
    (∀ j (hj : j < NativeRustcVmX64.tableLabels.length),
      (label NativeRustcVmX64.tableLabels[j]).toBitVec =
        (Int64.ofNat (lay.rodataAddrs.getD j 0)).toBitVec) ∧
    VerifyConfinedOn

end VmAsm.Statement.BinaryX64

end
