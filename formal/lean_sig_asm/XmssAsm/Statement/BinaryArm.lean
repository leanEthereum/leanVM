module

public import XmssAsm.Statement.Arm
public import Elf.Arm.BinaryBridge
public import NativeRustcArm.Code.Xmss.Names

/-!
# Linked-ELF binary verification statement for AArch64 leanXMSS

Specifies `xmssArmElfSpecFor` (the 7 proved core functions plus the bindings wrappers that a
`WrapperMode` selects, the 2 `.rodata` tables, hidden-symbol `.dynsym` non-export, and the dead
labels `deadLabels`) and states `LinkedElfVerifyConfined mode`: for any raw ELF64 `ByteArray` that
the pure Lean validator `verifyArmElf` accepts, the constructed Kraken `Host` satisfies the
conclusions of `VerifyConfined` and of the confined theorems of the selected wrappers
(`WrapperBoolConfined`, `WrapperCheckedInvalid`, `WrapperCheckedValidConfined`).
-/

@[expose] public section

namespace XmssAsm.Statement.BinaryArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge
open XmssAsm.Statement XmssAsm.Statement.Arm

/-- The labels the proved code refers to outside its functions and the two tables of
`xmssArmElfSpecFor`: the panic entries it calls, and the data that only its panic paths (blocks ending
in a call to a panic entry) refer to. A linked ELF may place them anywhere. -/
def deadLabels : List String :=
  [ Xmss.Symbols.trap0Label,
    Xmss.Symbols.trap1Label,
    Xmss.Symbols.rodata1Label,
    Xmss.Symbols.rodata2Label,
    Xmss.Symbols.rodata3Label,
    Xmss.Symbols.rodata4Label,
    Xmss.Symbols.rodata5Label ]

/-- Which bindings wrappers to include in the linked AArch64 ELF specification. -/
inductive WrapperMode where
  | none
  | bool
  | checked
  | all
  deriving Repr, BEq, DecidableEq

/-- Binary ELF64 specification for AArch64 `xmss_verify` plus the requested bindings wrappers. -/
def xmssArmElfSpecFor (mode : WrapperMode) : ArmElfSpec where
  codeFns :=
    [ (Xmss.XmssVerify.entryLabel, Xmss.XmssVerify.code),
      (Common.Memcpy.entryLabel, Common.Memcpy.code),
      (Common.Memset.entryLabel, Common.Memset.code),
      (Common.KeccakF.entryLabel, Common.KeccakF.code),
      (Common.Update.entryLabel, Common.Update.code),
      (Common.Finalize.entryLabel, Common.Finalize.code),
      (Common.Hash.entryLabel, Common.Hash.code) ] ++
    match mode with
    | .none => []
    | .bool => [ (Wrapper.XmssBool.entryLabel, Wrapper.XmssBool.code) ]
    | .checked => [ (Wrapper.XmssChecked.entryLabel, Wrapper.XmssChecked.code) ]
    | .all =>
      [ (Wrapper.XmssBool.entryLabel, Wrapper.XmssBool.code),
        (Wrapper.XmssChecked.entryLabel, Wrapper.XmssChecked.code) ]
  rodataSecs :=
    [ (NativeRustcArm.roundConstantsLabel, roundConstsBytes),
      (framedContextLabel, framedContextTable) ]
  hiddenSyms :=
    let base :=
      match mode with
      | .none => [ Xmss.XmssVerify.entryLabel ]
      | .bool => [ Xmss.XmssVerify.entryLabel, Wrapper.XmssBool.entryLabel ]
      | .checked => [ Xmss.XmssVerify.entryLabel, Wrapper.XmssChecked.entryLabel ]
      | .all => [ Xmss.XmssVerify.entryLabel, Wrapper.XmssBool.entryLabel, Wrapper.XmssChecked.entryLabel ]
    base ++ base.map (fun s => "__leanvm_proved_" ++ s)
  allowExt := fun l => deadLabels.contains l

/-- The conclusion of `VerifyConfined` on the host `Host`, without its `Placed` hypotheses: the
confined correctness, write framing and AAPCS64 ABI preservation of `xmss_verify`. -/
def VerifyConfinedOn [NativeRustcArm.Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData),
    RetOutside initState verifyCodes →
    StackOk initState xmssStackSize →
    ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState xmssStackSize →
    ReadOnlyBuf initState.dmem framedContextAddr framedContextBytes initState xmssStackSize →
    ReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState xmssStackSize →
    ReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList initState xmssStackSize →
    ReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList initState xmssStackSize →
    let allowedRegions := [
      (stackBottom initState xmssStackSize, xmssStackSize),
      (initState.regs.X0.toBitVec, pkSize), (initState.regs.X1.toBitVec, msgSize),
      (initState.regs.X2.toBitVec, sigSize),
      (roundConstsAddr, roundConstsSize), (framedContextAddr, framedContextSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = retOf confinedState ∧
        finalState.data.regs.X0 = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ (leafIndexOf initState.regs.X3.toBitVec) ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState xmssStackSize) xmssStackSize) ∧
        Saved confinedState finalState.data)
      ⟨confinedState, label NativeRustcArm.Xmss.XmssVerify.entryLabel⟩

/-- The conclusion of `WrapperBoolConfined` on the host `Host`, without its `Placed` hypotheses: the
confined correctness, write framing and AAPCS64 ABI preservation of `xmss_verify_bool`. -/
def WrapperBoolConfinedOn [NativeRustcArm.Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData),
    RetOutside initState (NativeRustcArm.Wrapper.XmssBool.code :: verifyCodes) →
    StackOk initState wrapperStackSize →
    WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState →
    WrapperReadOnlyBuf initState.dmem framedContextAddr framedContextBytes initState →
    WrapperReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState →
    WrapperReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList initState →
    WrapperReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList initState →
    let allowedRegions := [
      (stackBottom initState wrapperStackSize, wrapperStackSize),
      (initState.regs.X0.toBitVec, pkSize), (initState.regs.X1.toBitVec, msgSize),
      (initState.regs.X2.toBitVec, sigSize),
      (roundConstsAddr, roundConstsSize), (framedContextAddr, framedContextSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = retOf confinedState ∧
        finalState.data.regs.X0 = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ (leafIndexOf initState.regs.X3.toBitVec) ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState wrapperStackSize) wrapperStackSize) ∧
        Saved confinedState finalState.data)
      ⟨confinedState, label NativeRustcArm.Wrapper.XmssBool.entryLabel⟩

/-- The conclusion of `WrapperCheckedInvalid` on the host `Host`, without its `Placed` hypothesis:
`xmss_verify_checked` returns the error code of invalid arguments and changes no memory. -/
def WrapperCheckedInvalidOn [NativeRustcArm.Host] : Prop :=
  ∀ (initState : MachineData) (errCode : Nat),
    RetOutside initState [NativeRustcArm.Wrapper.XmssChecked.code] →
    checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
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
      ⟨confinedState, label NativeRustcArm.Wrapper.XmssChecked.entryLabel⟩

/-- The conclusion of `WrapperCheckedValidConfined` on the host `Host`, without its `Placed`
hypotheses: the confined correctness, write framing and AAPCS64 ABI preservation of
`xmss_verify_checked` on valid arguments. -/
def WrapperCheckedValidConfinedOn [NativeRustcArm.Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData),
    RetOutside initState (NativeRustcArm.Wrapper.XmssChecked.code :: verifyCodes) →
    checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = none →
    StackOk initState wrapperStackSize →
    WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState →
    WrapperReadOnlyBuf initState.dmem framedContextAddr framedContextBytes initState →
    WrapperReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState →
    WrapperReadOnlyBuf initState.dmem initState.regs.X2.toBitVec msgBytes.toList initState →
    WrapperReadOnlyBuf initState.dmem initState.regs.X4.toBitVec sigBytes.toList initState →
    let allowedRegions := [
      (stackBottom initState wrapperStackSize, wrapperStackSize),
      (initState.regs.X0.toBitVec, pkSize), (initState.regs.X2.toBitVec, msgSize),
      (initState.regs.X4.toBitVec, sigSize),
      (roundConstsAddr, roundConstsSize), (framedContextAddr, framedContextSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = retOf confinedState ∧
        finalState.data.regs.X0 = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ (leafIndexOf initState.regs.X6.toBitVec) ⟨msgBytes⟩ ⟨sigBytes⟩ then 0 else 1) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState wrapperStackSize) wrapperStackSize) ∧
        Saved confinedState finalState.data)
      ⟨confinedState, label NativeRustcArm.Wrapper.XmssChecked.entryLabel⟩

/-- The wrapper theorems that a linked ELF of `mode` concludes on the host `Host`: for each wrapper
that `mode` includes, the conclusions of its confined theorems (`WrapperBoolConfinedOn` for
`xmss_verify_bool`, `WrapperCheckedInvalidOn` and `WrapperCheckedValidConfinedOn` for
`xmss_verify_checked`). -/
def WrapperTheoremsOn [NativeRustcArm.Host] : WrapperMode → Prop
  | .none => True
  | .bool => WrapperBoolConfinedOn
  | .checked => WrapperCheckedInvalidOn ∧ WrapperCheckedValidConfinedOn
  | .all => WrapperBoolConfinedOn ∧ WrapperCheckedInvalidOn ∧ WrapperCheckedValidConfinedOn

/-- End-to-end linked-ELF statement for AArch64, for the wrappers of `mode`: for any ELF64 byte
array `elfBytes` and layout `lay` that `verifyArmElf` accepts against `xmssArmElfSpecFor mode`, the
`Host` that `mkArmHost` builds from the specification's proved programs and `lay` (at unshifted ELF
virtual addresses, `loadBias = 0`; a live `ET_DYN` load runs shifted by the loader's load bias)
puts the `.rodata` labels at their addresses in `lay`, and satisfies the conclusions of
`VerifyConfined` (`VerifyConfinedOn`) and of the confined theorems of each wrapper that `mode`
includes (`WrapperTheoremsOn mode`).

The statement is a layout instance of those theorems. Its proof uses only the structural part of
acceptance (`verifyArmElf_layout`): the `Host` holds the proved programs at the addresses of
`lay`, whatever `elfBytes` holds. That the bytes of `elfBytes` decode to these programs at these
addresses, and the `.rodata` and segment checks, are executable checks of `verifyArmElfBytes` that
no theorem uses. -/
def LinkedElfVerifyConfined (mode : WrapperMode) : Prop :=
  ∀ (elfBytes : ByteArray) (lay : ArmElfLayout)
    (hok : verifyArmElf (xmssArmElfSpecFor mode) elfBytes lay = .ok ()),
    letI : NativeRustcArm.Host := mkArmHost (xmssArmElfSpecFor mode) lay (verifyArmElf_structuralOk hok)
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    (framedContextAddr = (Int64.ofNat (lay.rodataAddrs.getD 1 0)).toBitVec) ∧
    VerifyConfinedOn ∧ WrapperTheoremsOn mode

end XmssAsm.Statement.BinaryArm

end
