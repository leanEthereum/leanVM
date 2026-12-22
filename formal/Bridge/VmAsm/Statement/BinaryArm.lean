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

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge VmAsm.Statement VmAsm.Statement.Arm
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

/-- The name the bindings give `leanvm_verify` in their object (`bindings/proved_vm`). -/
abbrev bindingsEntryName : String := "__leanvm_proved_vm_verify"

/-- Binary ELF64 specification for AArch64 `leanvm_verify`. -/
def vmArmElfSpec : ArmElfSpec where
  codeFns := vmFunctions
  rodataSecs := NativeRustcVmArm.tableLabels.map fun l ↦ (l, tableBytes l)
  hiddenSyms := [ NativeRustcVmArm.Vm.LeanvmVerify.entryLabel, bindingsEntryName,
    "__leanvm_proved_vm_memcpy", "__leanvm_proved_vm_memset" ]
  allowExt := fun l ↦ NativeRustcVmArm.deadLabels.contains l

open Classical in
/-- The conclusion of `VerifyConfined` on the host `Host`, without its placement hypothesis: the
confined correctness, write framing and ABI preservation of `leanvm_verify`. -/
def VerifyConfinedOn [Host] : Prop :=
  ∀ (bytes : List UInt8) (bytecode : List UInt64) (pub : Vector UInt64 4)
    (a : NativeVm.Entry.Areas)
    (initState : MachineData)
    (_hEntry : NativeVm.Entry.EntryPre initState.dmem (ctxOf initState) a bytes
      (NativeVm.Model.prepare bytecode) pub)
    (_hBytecodeLen : bytecode.length < 2 ^ 64)
    (_hStackOk : StackOk initState stackSize)
    (_hRetOutside : ∀ F ∈ vmFunctions, ∀ k, Placed F.2 k →
      ∀ j < F.2.length, retOf initState ≠ Host.addrOf (k + j))
    (_hTables : ∀ l ∈ NativeRustcVmArm.tableLabels,
      ReadOnlyBuf initState.dmem (Kraken.label! l).toBitVec (tableBytes l) initState)
    (_hCallerApart : ∀ r ∈ callerRegions (ctxOf initState) a bytes.length
        (NativeVm.Model.prepare bytecode).length, 0 < r.2 →
      Apart r.1 r.2 (stackBottom initState stackSize) stackSize ∧
        ∀ t ∈ tableRegions, Apart r.1 r.2 t.1 t.2),
    let allowedRegions :=
      callerRegions (ctxOf initState) a bytes.length (NativeVm.Model.prepare bytecode).length ++
        (stackBottom initState stackSize, stackSize) :: tableRegions
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retOf confinedState ∧
        finalState.data.regs.X0 =
          (if NativeVm.Entry.CountsOk a bytes.length (NativeVm.Model.prepare bytecode).length ∧
              NativeVm.Entry.AreasOk a bytes.length then
            (if Id.run (verifyWith (m := Id) keccakF1600 (bytecode.map K.ofLane) pub bytes) then 1 else 0)
          else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem (fun p ↦
          InRange a.work.toBitVec (8 * workWords) p ∨
            InRange (stackBottom confinedState stackSize) stackSize p) ∧
        Saved confinedState finalState.data)
      ⟨confinedState, Kraken.label! NativeRustcVmArm.Vm.LeanvmVerify.entryLabel⟩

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
      (Kraken.label! NativeRustcVmArm.tableLabels[j]).toBitVec =
        (Int64.ofNat (lay.rodataAddrs.getD j 0)).toBitVec) ∧
    VerifyConfinedOn

end VmAsm.Statement.BinaryArm

end
