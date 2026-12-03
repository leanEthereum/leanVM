module

public import SphincsAsm.Statement.Arm
public import Elf.Arm.BinaryBridge

/-!
# Linked-ELF binary verification statement for AArch64 leanSPHINCS

Specifies `sphincsArmElfSpec` (all 6 verified core functions plus the 2 pinned bindings wrappers,
the 2 `.rodata` tables, and hidden-symbol `.dynsym` non-export) and states `LinkedElfVerifyConfined`:
any raw ELF64 `ByteArray` accepted by the pure Lean decoder `verifyArmElf` (which also rejects all
FP/NEON/SVE encodings) satisfies the full machine-code confinement and AAPCS64 ABI-preservation
theorems (`VerifyConfined`, `WrapperBoolConfined`, `WrapperCheckedInvalid`,
`WrapperCheckedValidConfined`) on the constructed `NativeRustcArm.Host`.
-/

@[expose] public section

namespace SphincsAsm.Statement.BinaryArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge
open SphincsAsm.Statement SphincsAsm.Statement.Arm

/-- Unreachable Rust panic stubs and panic-location structs permitted to remain external in
AArch64 code sections. Never includes any internal branch label, verified function, or verified
`.rodata` table. -/
def sphincsArmDeadLabels : List Kraken.Label :=
  [ "_RNvNtCs8l20omZJ7ql_4core9panicking9panic_fmt",
    "_RNvNtNtCs8l20omZJ7ql_4core5slice5index16slice_index_fail",
    ".Lanon.a3eab490d7bb79746d86208fa5d3786c.12",
    ".Lanon.a3eab490d7bb79746d86208fa5d3786c.13",
    ".Lanon.a3eab490d7bb79746d86208fa5d3786c.15",
    ".Lanon.a3eab490d7bb79746d86208fa5d3786c.16",
    ".Lanon.bee145f0cb2eac5728ff95be1b200579.4" ]

/-- Which bindings wrappers to include in the linked AArch64 ELF specification. -/
inductive WrapperMode where
  | none
  | bool
  | checked
  | all
  deriving Repr, BEq, DecidableEq

/-- Binary ELF64 specification for AArch64 `sphincs_verify` plus the requested bindings wrappers. -/
def sphincsArmElfSpecFor (mode : WrapperMode) : ArmElfSpec where
  codeFns :=
    [ (Sphincs.SphincsVerify.entryLabel, Sphincs.SphincsVerify.code),
      (Common.Memcpy.entryLabel, Common.Memcpy.code),
      (Common.Memset.entryLabel, Common.Memset.code),
      (Common.KeccakF.entryLabel, Common.KeccakF.code),
      (Common.Update.entryLabel, Common.Update.code),
      (Common.Finalize.entryLabel, Common.Finalize.code) ] ++
    match mode with
    | .none => []
    | .bool => [ (Wrapper.Bool.entryLabel, Wrapper.Bool.code) ]
    | .checked => [ (Wrapper.Checked.entryLabel, Wrapper.Checked.code) ]
    | .all =>
      [ (Wrapper.Bool.entryLabel, Wrapper.Bool.code),
        (Wrapper.Checked.entryLabel, Wrapper.Checked.code) ]
  rodataSecs :=
    [ (NativeRustcArm.roundConstantsLabel, roundConstsBytes),
      (NativeRustcArm.layerHeightsLabel, layerHeightsBytes) ]
  hiddenSyms :=
    let base :=
      match mode with
      | .none => [ Sphincs.SphincsVerify.entryLabel ]
      | .bool => [ Sphincs.SphincsVerify.entryLabel, Wrapper.Bool.entryLabel ]
      | .checked => [ Sphincs.SphincsVerify.entryLabel, Wrapper.Checked.entryLabel ]
      | .all => [ Sphincs.SphincsVerify.entryLabel, Wrapper.Bool.entryLabel, Wrapper.Checked.entryLabel ]
    base ++ base.map (fun s => "__leanvm_proved_" ++ s)
  allowExt := fun l => sphincsArmDeadLabels.contains l

/-- Binary ELF64 specification for AArch64 `sphincs_verify` (and optionally both bindings wrappers). -/
def sphincsArmElfSpec (withWrappers : Bool := true) : ArmElfSpec :=
  sphincsArmElfSpecFor (if withWrappers then .all else .none)

/-- End-to-end linked-ELF statement for AArch64: for any ELF64 byte array `elfBytes` and layout
`lay` that `verifyArmElf` accepts, the `Host` that `mkArmHost` builds from the specification's
proved programs and `lay` (at unshifted ELF virtual addresses, `loadBias = 0`; a live `ET_DYN` load
runs shifted by the loader's load bias) satisfies, with the `.rodata` labels at their addresses in
`lay`, the confined machine-code theorems of `sphincs_verify` (`VerifyConfined`),
`sphincs_verify_bool` (`WrapperBoolConfined`) and `sphincs_verify_checked`
(`WrapperCheckedInvalid`, `WrapperCheckedValidConfined`).

The statement is a layout instance of those theorems. Its proof uses only the structural part of
acceptance (`verifyArmElf_layout`): the `Host` holds the proved programs at the addresses of `lay`,
whatever `elfBytes` holds. That the bytes of `elfBytes` decode to these programs at these addresses,
and the `.rodata` and segment checks, are executable checks of `verifyArmElfBytes` that no theorem
uses. -/
def LinkedElfVerifyConfined : Prop :=
  ∀ (elfBytes : ByteArray) (lay : ArmElfLayout)
    (hok : verifyArmElf (sphincsArmElfSpec true) elfBytes lay = .ok ()),
    letI : NativeRustcArm.Host := mkArmHost (sphincsArmElfSpec true) lay (verifyArmElf_structuralOk hok)
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    (layerHeightsAddr = (Int64.ofNat (lay.rodataAddrs.getD 1 0)).toBitVec) ∧
    (∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
      (initState : MachineData),
      StackOk initState sphincsStackSize →
      ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState sphincsStackSize →
      ReadOnlyBuf initState.dmem layerHeightsAddr layerHeightsBytes initState sphincsStackSize →
      ReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState sphincsStackSize →
      ReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList initState sphincsStackSize →
      ReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList initState sphincsStackSize →
      let allowedRegions := [
        (stackBottom initState sphincsStackSize, sphincsStackSize),
        (initState.regs.X0.toBitVec, pkSize), (initState.regs.X1.toBitVec, msgSize),
        (initState.regs.X2.toBitVec, sigSize),
        (roundConstsAddr, roundConstsSize), (layerHeightsAddr, layerHeightsSize)]
      let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
      (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
      Eventually (step1 NativeRustcArm.Host.exe)
        (fun finalState ↦
          finalState.pc = retOf confinedState ∧
          finalState.data.regs.X0 = (if _root_.Sphincs.verifyWithKeccak
            (Native.SphincsVerifier.decodePk pkBytes.toList)
            (Native.SphincsVerifier.decodeMsg msgBytes.toList)
            (Native.SphincsVerifier.decodeSig sigBytes.toList) then 1 else 0) ∧
          SameOutside confinedState.dmem finalState.data.dmem
            (InRange (stackBottom confinedState sphincsStackSize) sphincsStackSize) ∧
          Saved confinedState finalState.data)
        ⟨confinedState, label NativeRustcArm.Sphincs.SphincsVerify.entryLabel⟩) ∧
    (∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
      (initState : MachineData),
      StackOk initState wrapperStackSize →
      WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState →
      WrapperReadOnlyBuf initState.dmem layerHeightsAddr layerHeightsBytes initState →
      WrapperReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState →
      WrapperReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList initState →
      WrapperReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList initState →
      let allowedRegions := [
        (stackBottom initState wrapperStackSize, wrapperStackSize),
        (initState.regs.X0.toBitVec, pkSize), (initState.regs.X1.toBitVec, msgSize),
        (initState.regs.X2.toBitVec, sigSize),
        (roundConstsAddr, roundConstsSize), (layerHeightsAddr, layerHeightsSize)]
      let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
      (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
      Eventually (step1 NativeRustcArm.Host.exe)
        (fun finalState ↦
          finalState.pc = retOf confinedState ∧
          finalState.data.regs.X0 = (if _root_.Sphincs.verifyWithKeccak
            (Native.SphincsVerifier.decodePk pkBytes.toList)
            (Native.SphincsVerifier.decodeMsg msgBytes.toList)
            (Native.SphincsVerifier.decodeSig sigBytes.toList) then 1 else 0) ∧
          SameOutside confinedState.dmem finalState.data.dmem
            (InRange (stackBottom confinedState wrapperStackSize) wrapperStackSize) ∧
          Saved confinedState finalState.data)
        ⟨confinedState, label NativeRustcArm.Wrapper.Bool.entryLabel⟩) ∧
    (∀ (initState : MachineData) (errCode : Nat),
      Native.SphincsVerifier.checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
        initState.regs.X2.toBitVec initState.regs.X3.toBitVec
        initState.regs.X4.toBitVec initState.regs.X5.toBitVec = some errCode →
      let confinedState := { initState with dmem := restrictMemory initState.dmem [] }
      (∀ addr, confinedState.dmem.get? addr = none) ∧
      Eventually (step1 NativeRustcArm.Host.exe)
        (fun finalState ↦
          finalState.pc = retOf confinedState ∧
          finalState.data.regs.X0 = UInt64.ofNat errCode ∧
          finalState.data.dmem = confinedState.dmem ∧
          Saved confinedState finalState.data)
        ⟨confinedState, label NativeRustcArm.Wrapper.Checked.entryLabel⟩) ∧
    (∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
      (initState : MachineData),
      Native.SphincsVerifier.checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
        initState.regs.X2.toBitVec initState.regs.X3.toBitVec
        initState.regs.X4.toBitVec initState.regs.X5.toBitVec = none →
      StackOk initState wrapperStackSize →
      WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState →
      WrapperReadOnlyBuf initState.dmem layerHeightsAddr layerHeightsBytes initState →
      WrapperReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState →
      WrapperReadOnlyBuf initState.dmem initState.regs.X2.toBitVec msgBytes.toList initState →
      WrapperReadOnlyBuf initState.dmem initState.regs.X4.toBitVec sigBytes.toList initState →
      let allowedRegions := [
        (stackBottom initState wrapperStackSize, wrapperStackSize),
        (initState.regs.X0.toBitVec, pkSize), (initState.regs.X2.toBitVec, msgSize),
        (initState.regs.X4.toBitVec, sigSize),
        (roundConstsAddr, roundConstsSize), (layerHeightsAddr, layerHeightsSize)]
      let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
      (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
      Eventually (step1 NativeRustcArm.Host.exe)
        (fun finalState ↦
          finalState.pc = retOf confinedState ∧
          finalState.data.regs.X0 = (if _root_.Sphincs.verifyWithKeccak
            (Native.SphincsVerifier.decodePk pkBytes.toList)
            (Native.SphincsVerifier.decodeMsg msgBytes.toList)
            (Native.SphincsVerifier.decodeSig sigBytes.toList) then 0 else 1) ∧
          SameOutside confinedState.dmem finalState.data.dmem
            (InRange (stackBottom confinedState wrapperStackSize) wrapperStackSize) ∧
          Saved confinedState finalState.data)
        ⟨confinedState, label NativeRustcArm.Wrapper.Checked.entryLabel⟩)

end SphincsAsm.Statement.BinaryArm

end
