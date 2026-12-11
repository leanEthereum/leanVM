module

public import SphincsAsm.Statement.BinaryArm
public import Elf.Arm.ByteMachine

/-!
# The byte-machine statement for AArch64 `sphincs_verify`

`LinkedElfVerifyConfined` (`SphincsAsm.Statement.BinaryArm`) states the contract of `sphincs_verify`
on Kraken's `Host`: a program of instruction syntax trees. `LoadedVerifyConfined` states it on the
byte machine of `Elf.Arm.ByteMachine`, whose code is bytes that each step fetches and decodes: for
any code memory that holds, at the addresses of a structurally checked layout, bytes that
`matchArmProgram` accepts for the nine proved functions, every run of the byte machine from the
entry of `sphincs_verify` reaches the postcondition of `VerifyConfined`.

`closedSpec` is the specification of `sphincsArmElfSpecFor .none` in which every label has an
address: the labels of `NativeRustcArm.deadLabels` (the panic entries and the data of the panic
paths), which `sphincsArmElfSpecFor` lets a linked file place anywhere and leaves unchecked, are
tables of no bytes here, so a layout gives each an address and `matchArmProgram` checks every
reference to them against it.
-/

@[expose] public section

namespace SphincsAsm.Statement.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open SphincsAsm.Statement SphincsAsm.Statement.Arm SphincsAsm.Statement.BinaryArm

/-- The specification of `sphincs_verify` and its eight callees in which every label has an
address: `sphincsArmElfSpecFor .none`, with each label of `NativeRustcArm.deadLabels` as a table of
no bytes, and no label allowed to stay unresolved. -/
def closedSpec : ArmElfSpec :=
  { sphincsArmElfSpecFor .none with
    rodataSecs := (sphincsArmElfSpecFor .none).rodataSecs ++
      NativeRustcArm.deadLabels.map fun l => (l, [])
    allowExt := fun _ => false }

/-- The three tables `sphincs_verify` reads are in the data memory of the entry state `s`: each is a
read-only buffer at its label's address, apart from the stack of `sphincs_verify`. These are the
table hypotheses of `VerifyConfinedOn`. They are assumed of the entry state: nothing here says
where the bytes come from. -/
def TablesInMemory [NativeRustcArm.Host] (s : MachineData) : Prop :=
  ReadOnlyBuf s.dmem roundConstsAddr roundConstsBytes s sphincsStackSize ∧
  ReadOnlyBuf s.dmem oneByteAddr oneByteBytes s sphincsStackSize ∧
  ReadOnlyBuf s.dmem frameAddr frameBytes s sphincsStackSize

/-- `VerifyConfinedOn` on a machine over the code memory `code`: the hypotheses and the
postcondition of `VerifyConfinedOn`, with every run of the machine (`Run post s`: every run from
`s` reaches `post`) in place of every run of the host, and the code memory unchanged at the end.
`Tables` is the hypothesis on the entry state about the three tables: `TablesInMemory` gives the
table hypotheses of `VerifyConfinedOn`. -/
def VerifyConfinedRunOn (Run : @Post ByteMachine.State → ByteMachine.State → Prop) (code : CodeMem)
    (Tables : MachineData → Prop) [NativeRustcArm.Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData),
    RetOutside initState verifyCodes →
    StackOk initState sphincsStackSize →
    Tables initState →
    ReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState sphincsStackSize →
    ReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList initState sphincsStackSize →
    ReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList initState sphincsStackSize →
    let allowedRegions := [
      (stackBottom initState sphincsStackSize, sphincsStackSize),
      (initState.regs.X0.toBitVec, pkSize), (initState.regs.X1.toBitVec, msgSize),
      (initState.regs.X2.toBitVec, sigSize),
      (roundConstsAddr, roundConstsSize), (oneByteAddr, oneByteSize), (frameAddr, frameSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Run
      (fun final ↦
        final.code = code ∧
        final.cpu.pc = retOf confinedState ∧
        final.cpu.data.regs.X0 =
          (if _root_.Sphincs.verifyWithKeccak ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside confinedState.dmem final.cpu.data.dmem
          (InRange (stackBottom confinedState sphincsStackSize) sphincsStackSize) ∧
        Saved confinedState final.cpu.data)
      ⟨code, ⟨confinedState, label NativeRustcArm.Sphincs.SphincsVerify.entryLabel⟩⟩

/-- `VerifyConfinedRunOn` for the byte machine of `Elf.Arm.ByteMachine`, which decodes with
`decodeArmWord`, with the tables assumed in the data memory of the entry state. -/
def VerifyConfinedBytesOn (code : CodeMem) [NativeRustcArm.Host] : Prop :=
  VerifyConfinedRunOn ByteMachine.Run code TablesInMemory

/-- **The contract of `sphincs_verify` on the byte machine.** Let `lay` be a layout that passes the
structural checks for `closedSpec`, and `code` a code memory that holds, at the address `lay` gives
each of the nine functions, bytes that `matchArmProgram` accepts for it under the label table of
`lay`. Then the three tables and the entry of `sphincs_verify` are at their addresses in `lay`, and
`VerifyConfinedBytesOn code` holds.

The code memory is any that holds the accepted bytes, so the statement is about code alone: the
three tables are hypotheses on the data memory of the entry state (`TablesInMemory`).
`SphincsAsm.Statement.FileArm.FileVerifyConfined` takes them from a file.

The `Host` of the statement gives the labels their addresses (`roundConstsAddr`, the entry, and the
code ranges of `RetOutside`); the machine that runs is the byte machine, over `code`. -/
def LoadedVerifyConfined : Prop :=
  ∀ (lay : ArmElfLayout) (hst : lay.structuralOk closedSpec = true) (code : CodeMem),
    Loaded code (tableLookup (lay.labelTable closedSpec)) (lay.placedFns closedSpec) →
    letI : NativeRustcArm.Host := mkArmHost closedSpec lay hst
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    (oneByteAddr = (Int64.ofNat (lay.rodataAddrs.getD 1 0)).toBitVec) ∧
    (frameAddr = (Int64.ofNat (lay.rodataAddrs.getD 2 0)).toBitVec) ∧
    (label NativeRustcArm.Sphincs.SphincsVerify.entryLabel = Int64.ofNat (lay.codeAddrs.getD 0 0)) ∧
    VerifyConfinedBytesOn code

end SphincsAsm.Statement.BytesArm

end
