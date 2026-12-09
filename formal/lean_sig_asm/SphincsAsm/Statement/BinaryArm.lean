module

public import SphincsAsm.Statement.Arm
public import Elf.Arm.BinaryBridge

/-!
# Linked-ELF binary verification statement for AArch64 leanSPHINCS

Specifies `sphincsArmElfSpecFor` (the 9 proved core functions plus the bindings wrappers that a
`WrapperMode` selects, the 3 `.rodata` tables, hidden-symbol `.dynsym` non-export, and the dead
labels `NativeRustcArm.deadLabels`) and states `LinkedElfVerifyConfined mode`: for any raw ELF64
`ByteArray` that the pure Lean validator `verifyArmElf` accepts (which also rejects all FP/NEON/SVE
encodings), the constructed `NativeRustcArm.Host` satisfies the conclusions of `VerifyConfined` and
of the confined theorems of the selected wrappers (`WrapperBoolConfined`, `WrapperCheckedInvalid`,
`WrapperCheckedValidConfined`).
-/

@[expose] public section

namespace SphincsAsm.Statement.BinaryArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge
open SphincsAsm.Statement SphincsAsm.Statement.Arm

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
      (Common.Finalize.entryLabel, Common.Finalize.code),
      (Common.Hash.entryLabel, Common.Hash.code),
      (Sphincs.WotsLeaf.entryLabel, Sphincs.WotsLeaf.code),
      (Sphincs.TreeFold.entryLabel, Sphincs.TreeFold.code) ] ++
    match mode with
    | .none => []
    | .bool => [ (Wrapper.Bool.entryLabel, Wrapper.Bool.code) ]
    | .checked => [ (Wrapper.Checked.entryLabel, Wrapper.Checked.code) ]
    | .all =>
      [ (Wrapper.Bool.entryLabel, Wrapper.Bool.code),
        (Wrapper.Checked.entryLabel, Wrapper.Checked.code) ]
  rodataSecs :=
    [ (NativeRustcArm.roundConstantsLabel, roundConstsBytes),
      (NativeRustcArm.oneByteLabel, oneByteBytes),
      (NativeRustcArm.frameLabel, frameBytes) ]
  hiddenSyms :=
    let base :=
      match mode with
      | .none => [ Sphincs.SphincsVerify.entryLabel ]
      | .bool => [ Sphincs.SphincsVerify.entryLabel, Wrapper.Bool.entryLabel ]
      | .checked => [ Sphincs.SphincsVerify.entryLabel, Wrapper.Checked.entryLabel ]
      | .all => [ Sphincs.SphincsVerify.entryLabel, Wrapper.Bool.entryLabel, Wrapper.Checked.entryLabel ]
    base ++ base.map (fun s => "__leanvm_proved_" ++ s)
  allowExt := fun l => NativeRustcArm.deadLabels.contains l

/-- Binary ELF64 specification for AArch64 `sphincs_verify` (and optionally both bindings wrappers). -/
def sphincsArmElfSpec (withWrappers : Bool := true) : ArmElfSpec :=
  sphincsArmElfSpecFor (if withWrappers then .all else .none)

/-- The conclusion of `VerifyConfined` on the host `Host`, without its `Placed` hypotheses: the
confined correctness, write framing and AAPCS64 ABI preservation of `sphincs_verify`. -/
def VerifyConfinedOn [NativeRustcArm.Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData),
    RetOutside initState verifyCodes →
    StackOk initState sphincsStackSize →
    ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState sphincsStackSize →
    ReadOnlyBuf initState.dmem oneByteAddr oneByteBytes initState sphincsStackSize →
    ReadOnlyBuf initState.dmem frameAddr frameBytes initState sphincsStackSize →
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
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = retOf confinedState ∧
        finalState.data.regs.X0 = (if _root_.Sphincs.verifyWithKeccak ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState sphincsStackSize) sphincsStackSize) ∧
        Saved confinedState finalState.data)
      ⟨confinedState, label NativeRustcArm.Sphincs.SphincsVerify.entryLabel⟩

/-- The conclusion of `WrapperBoolConfined` on the host `Host`, without its `Placed` hypotheses: the
confined correctness, write framing and AAPCS64 ABI preservation of `sphincs_verify_bool`. -/
def WrapperBoolConfinedOn [NativeRustcArm.Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData),
    RetOutside initState (NativeRustcArm.Wrapper.Bool.code :: verifyCodes) →
    StackOk initState wrapperStackSize →
    WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState →
    WrapperReadOnlyBuf initState.dmem oneByteAddr oneByteBytes initState →
    WrapperReadOnlyBuf initState.dmem frameAddr frameBytes initState →
    WrapperReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState →
    WrapperReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList initState →
    WrapperReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList initState →
    let allowedRegions := [
      (stackBottom initState wrapperStackSize, wrapperStackSize),
      (initState.regs.X0.toBitVec, pkSize), (initState.regs.X1.toBitVec, msgSize),
      (initState.regs.X2.toBitVec, sigSize),
      (roundConstsAddr, roundConstsSize), (oneByteAddr, oneByteSize), (frameAddr, frameSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = retOf confinedState ∧
        finalState.data.regs.X0 = (if _root_.Sphincs.verifyWithKeccak ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState wrapperStackSize) wrapperStackSize) ∧
        Saved confinedState finalState.data)
      ⟨confinedState, label NativeRustcArm.Wrapper.Bool.entryLabel⟩

/-- The conclusion of `WrapperCheckedInvalid` on the host `Host`, without its `Placed` hypothesis:
`sphincs_verify_checked` returns the error code of invalid arguments and changes no memory. -/
def WrapperCheckedInvalidOn [NativeRustcArm.Host] : Prop :=
  ∀ (initState : MachineData) (errCode : Nat),
    RetOutside initState [NativeRustcArm.Wrapper.Checked.code] →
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
      ⟨confinedState, label NativeRustcArm.Wrapper.Checked.entryLabel⟩

/-- The conclusion of `WrapperCheckedValidConfined` on the host `Host`, without its `Placed`
hypotheses: the confined correctness, write framing and AAPCS64 ABI preservation of
`sphincs_verify_checked` on valid arguments. -/
def WrapperCheckedValidConfinedOn [NativeRustcArm.Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData),
    RetOutside initState (NativeRustcArm.Wrapper.Checked.code :: verifyCodes) →
    Native.SphincsVerifier.checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = none →
    StackOk initState wrapperStackSize →
    WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState →
    WrapperReadOnlyBuf initState.dmem oneByteAddr oneByteBytes initState →
    WrapperReadOnlyBuf initState.dmem frameAddr frameBytes initState →
    WrapperReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState →
    WrapperReadOnlyBuf initState.dmem initState.regs.X2.toBitVec msgBytes.toList initState →
    WrapperReadOnlyBuf initState.dmem initState.regs.X4.toBitVec sigBytes.toList initState →
    let allowedRegions := [
      (stackBottom initState wrapperStackSize, wrapperStackSize),
      (initState.regs.X0.toBitVec, pkSize), (initState.regs.X2.toBitVec, msgSize),
      (initState.regs.X4.toBitVec, sigSize),
      (roundConstsAddr, roundConstsSize), (oneByteAddr, oneByteSize), (frameAddr, frameSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = retOf confinedState ∧
        finalState.data.regs.X0 = (if _root_.Sphincs.verifyWithKeccak ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 0 else 1) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState wrapperStackSize) wrapperStackSize) ∧
        Saved confinedState finalState.data)
      ⟨confinedState, label NativeRustcArm.Wrapper.Checked.entryLabel⟩

/-- The wrapper theorems that a linked ELF of `mode` concludes on the host `Host`: for each wrapper
that `mode` includes, the conclusions of its confined theorems (`WrapperBoolConfinedOn` for
`sphincs_verify_bool`, `WrapperCheckedInvalidOn` and `WrapperCheckedValidConfinedOn` for
`sphincs_verify_checked`). -/
def WrapperTheoremsOn [NativeRustcArm.Host] : WrapperMode → Prop
  | .none => True
  | .bool => WrapperBoolConfinedOn
  | .checked => WrapperCheckedInvalidOn ∧ WrapperCheckedValidConfinedOn
  | .all => WrapperBoolConfinedOn ∧ WrapperCheckedInvalidOn ∧ WrapperCheckedValidConfinedOn

/-- End-to-end linked-ELF statement for AArch64, for the wrappers of `mode`: for any ELF64 byte
array `elfBytes` and layout `lay` that `verifyArmElf` accepts against `sphincsArmElfSpecFor mode`,
the `Host` that `mkArmHost` builds from the specification's proved programs and `lay` (at unshifted
ELF virtual addresses, `loadBias = 0`; a live `ET_DYN` load runs shifted by the loader's load
bias) puts the `.rodata` labels at their addresses in `lay`, and satisfies the conclusions of
`VerifyConfined` (`VerifyConfinedOn`) and of the confined theorems of each wrapper that `mode`
includes (`WrapperTheoremsOn mode`).

The statement is a layout instance of those theorems. Its proof uses only the structural part of
acceptance (`verifyArmElf_layout`): the `Host` holds the proved programs at the addresses of
`lay`, whatever `elfBytes` holds. That the bytes of `elfBytes` decode to these programs at these
addresses, and the `.rodata` and segment checks, are executable checks of
`verifyArmElfBytes` that no theorem uses. -/
def LinkedElfVerifyConfined (mode : WrapperMode) : Prop :=
  ∀ (elfBytes : ByteArray) (lay : ArmElfLayout)
    (hok : verifyArmElf (sphincsArmElfSpecFor mode) elfBytes lay = .ok ()),
    letI : NativeRustcArm.Host := mkArmHost (sphincsArmElfSpecFor mode) lay (verifyArmElf_structuralOk hok)
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    (oneByteAddr = (Int64.ofNat (lay.rodataAddrs.getD 1 0)).toBitVec) ∧
    (frameAddr = (Int64.ofNat (lay.rodataAddrs.getD 2 0)).toBitVec) ∧
    VerifyConfinedOn ∧ WrapperTheoremsOn mode

end SphincsAsm.Statement.BinaryArm

end
