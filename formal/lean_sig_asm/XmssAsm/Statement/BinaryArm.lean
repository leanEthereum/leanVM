module

public import XmssAsm.Statement.Arm
public import Elf.Arm.BinaryBridge
public import NativeRustcArm.Code.Xmss.Names

/-!
# Linked-ELF binary verification statement for AArch64 leanXMSS

Specifies `xmssArmElfSpec` (the 7 proved functions, the 2 `.rodata` tables, hidden-symbol `.dynsym`
non-export, and the dead labels `deadLabels`) and states `LinkedElfVerifyConfined`: for any raw
ELF64 `ByteArray` that the pure Lean validator `verifyArmElf` accepts, the constructed Kraken `Host`
satisfies the conclusion of `VerifyConfined`.
-/

@[expose] public section

namespace XmssAsm.Statement.BinaryArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge
open XmssAsm.Statement XmssAsm.Statement.Arm

/-- The labels the proved code refers to outside its functions and the two tables of
`xmssArmElfSpec`: the panic entries it calls, and the data that only its panic paths (blocks ending
in a call to a panic entry) refer to. A linked ELF may place them anywhere. -/
def deadLabels : List String :=
  [ Xmss.Symbols.trap0Label,
    Xmss.Symbols.trap1Label,
    Xmss.Symbols.rodata1Label,
    Xmss.Symbols.rodata2Label,
    Xmss.Symbols.rodata3Label,
    Xmss.Symbols.rodata4Label,
    Xmss.Symbols.rodata5Label ]

/-- Binary ELF64 specification for AArch64 `xmss_verify`. -/
def xmssArmElfSpec : ArmElfSpec where
  codeFns :=
    [ (Xmss.XmssVerify.entryLabel, Xmss.XmssVerify.code),
      (Common.Memcpy.entryLabel, Common.Memcpy.code),
      (Common.Memset.entryLabel, Common.Memset.code),
      (Common.KeccakF.entryLabel, Common.KeccakF.code),
      (Common.Update.entryLabel, Common.Update.code),
      (Common.Finalize.entryLabel, Common.Finalize.code),
      (Common.Hash.entryLabel, Common.Hash.code) ]
  rodataSecs :=
    [ (NativeRustcArm.roundConstantsLabel, roundConstsBytes),
      (framedContextLabel, framedContextBytes) ]
  hiddenSyms :=
    let base := [ Xmss.XmssVerify.entryLabel ]
    base ++ base.map (fun s => "__leanvm_proved_" ++ s)
  allowExt := fun l => deadLabels.contains l

/-- The conclusion of `VerifyConfined` on the host `Host`, without its `Placed` hypotheses: the
confined correctness, write framing and AAPCS64 ABI preservation of `xmss_verify`. -/
def VerifyConfinedOn [NativeRustcArm.Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData),
    retOf initState ≠ label NativeRustcArm.Xmss.XmssVerify.entryLabel →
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
        finalState.data.regs.X0 = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState xmssStackSize) xmssStackSize) ∧
        Saved confinedState finalState.data)
      ⟨confinedState, label NativeRustcArm.Xmss.XmssVerify.entryLabel⟩

/-- End-to-end linked-ELF statement for AArch64: for any ELF64 byte array `elfBytes` and layout
`lay` that `verifyArmElf` accepts against `xmssArmElfSpec`, the `Host` that `mkArmHost` builds from
the specification's proved programs and `lay` (at unshifted ELF virtual addresses, `loadBias = 0`;
a live `ET_DYN` load runs shifted by the loader's load bias) puts the `.rodata` labels at their
addresses in `lay`, and satisfies the conclusion of `VerifyConfined` (`VerifyConfinedOn`).

The statement is a layout instance of that theorem. Its proof uses only the structural part of
acceptance (`verifyArmElf_layout`): the `Host` holds the proved programs at the addresses of
`lay`, whatever `elfBytes` holds. That the bytes of `elfBytes` decode to these programs at these
addresses, and the `.rodata` and segment checks, are executable checks of `verifyArmElfBytes` that
no theorem uses. -/
def LinkedElfVerifyConfined : Prop :=
  ∀ (elfBytes : ByteArray) (lay : ArmElfLayout)
    (hok : verifyArmElf xmssArmElfSpec elfBytes lay = .ok ()),
    letI : NativeRustcArm.Host := mkArmHost xmssArmElfSpec lay (verifyArmElf_structuralOk hok)
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    (framedContextAddr = (Int64.ofNat (lay.rodataAddrs.getD 1 0)).toBitVec) ∧
    VerifyConfinedOn

end XmssAsm.Statement.BinaryArm

end
