module

public import Bridge.VmAsm.Statement.X64
public import Bridge.Elf.X64.BinaryBridge

/-!
# Linked-ELF binary verification statement for the x86-64 leanVM verifier

Specifies `vmX64ElfSpec` (the proved functions of `leanvm_verify`'s call tree, their `.rodata`
tables, the RELRO-protected `memcpy` and `memset` GOT slots, `leanvm_verify` and its bindings name
not exported, and the dead labels `NativeRustcVmX64.deadLabels`) and states
`LinkedElfVerifyConfined`: for any raw ELF64 `ByteArray` that the pure Lean validator
`verifyX64Elf` accepts, the constructed Kraken `Host` puts each table's label at its address in the
layout and satisfies the conclusion of `VerifyConfined`.
-/

@[expose] public section

namespace VmAsm.Statement.BinaryX64

open NativeRustc NativeRustcX64 NativeRustcX64.BinaryBridge VmAsm.Statement VmAsm.Statement.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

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

open Classical in
/-- The conclusion of `VerifyConfined` on the host `Host`, without its placement hypothesis: the
confined correctness, write framing and ABI preservation of `leanvm_verify`. -/
def VerifyConfinedOn [Host] : Prop :=
  ∀ (bytes : List UInt8) (bytecode : List UInt64) (pub : Vector UInt64 4)
    (a : NativeVm.Entry.Areas)
    (initState : MachineData)
    (retAddr : Int64)
    (_hEntry : NativeVm.Entry.EntryPre initState.dmem (ctxOf initState) a bytes
      (NativeVm.Model.prepare bytecode) pub)
    (_hBytecodeLen : bytecode.length < 2 ^ 64)
    (_hStackOk : StackOk initState leanvmStackSizeX64)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState)
      (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hTables : ∀ l ∈ NativeRustcVmX64.tableLabels,
      ReadOnlyBuf initState.dmem (Kraken.label! l).toBitVec (tableBytes l) initState)
    (_hCallerApart : ∀ r ∈ callerRegions (ctxOf initState) a bytes.length
        (NativeVm.Model.prepare bytecode).length, 0 < r.2 →
      Apart r.1 r.2 (stackBottom initState leanvmStackSizeX64) (leanvmStackSizeX64 + retAddrSize) ∧
        ∀ t ∈ tableRegions, Apart r.1 r.2 t.1 t.2)
    (_hGotSlots : GotAt initState leanvmStackSizeX64
      (callerRegions (ctxOf initState) a bytes.length (NativeVm.Model.prepare bytecode).length ++
        tableRegions) ["memcpy", "memset"]),
    let allowedRegions :=
      callerRegions (ctxOf initState) a bytes.length (NativeVm.Model.prepare bytecode).length ++
        (stackBottom initState leanvmStackSizeX64, leanvmStackSizeX64 + retAddrSize) ::
          (tableRegions ++ [(gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)])
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax =
          (if NativeVm.Entry.CountsOk a bytes.length (NativeVm.Model.prepare bytecode).length ∧
              NativeVm.Entry.AreasOk a bytes.length then
            (if Id.run (verifyWith (m := Id) keccakF1600 (bytecode.map K.ofLane) pub bytes) then 1 else 0)
          else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem (fun p ↦
          InRange a.work.toBitVec (8 * workWords) p ∨
            InRange (stackBottom confinedState leanvmStackSizeX64) leanvmStackSizeX64 p) ∧
        Saved confinedState finalState.data ∧
        finalState.data.zmms = confinedState.zmms ∧
        finalState.data.df = confinedState.df)
      ⟨confinedState, Kraken.label! NativeRustcVmX64.Vm.LeanvmVerify.entryLabel⟩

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
      (Kraken.label! NativeRustcVmX64.tableLabels[j]).toBitVec =
        (Int64.ofNat (lay.rodataAddrs.getD j 0)).toBitVec) ∧
    VerifyConfinedOn

end VmAsm.Statement.BinaryX64

end
