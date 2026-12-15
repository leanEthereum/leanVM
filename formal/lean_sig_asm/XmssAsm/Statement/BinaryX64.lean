module

public import XmssAsm.Statement.X64
public import Elf.X64.BinaryBridge
public import NativeRustcX64.Code.Xmss.Names

/-!
# Linked-ELF binary verification statement for x86-64 leanXMSS

Specifies `xmssX64ElfSpecFor` (the 7 proved core functions plus the bindings wrappers that a
`WrapperMode` selects, the round constants' `.rodata` table, the RELRO-protected GOT slots,
hidden-symbol `.dynsym` non-export, and the dead labels `deadLabels`) and states
`LinkedElfVerifyConfined mode`: for any raw ELF64 `ByteArray` that the pure Lean validator
`verifyX64Elf` accepts, the constructed Kraken `Host` satisfies the conclusions of `VerifyConfined`
and of the confined theorems of the selected wrappers (`WrapperBoolConfined`,
`WrapperCheckedInvalid`, `WrapperCheckedValidConfined`).
-/

@[expose] public section

namespace XmssAsm.Statement.BinaryX64

open NativeRustc NativeRustcX64 NativeRustcX64.BinaryBridge
open LeanVM.Protocol.KeccakHash XmssAsm.Statement XmssAsm.Statement.X64

/-- The labels the proved code refers to outside its functions and the round constants: the panic
entries it calls. A linked ELF may place them anywhere. -/
def deadLabels : List String :=
  [ Xmss.Symbols.trap0Label,
    Xmss.Symbols.trap1Label ]

/-- Which bindings wrappers to include in the linked x86-64 ELF specification. -/
inductive WrapperMode where
  | none
  | bool
  | checked
  | all
  deriving Repr, BEq, DecidableEq

/-- Binary ELF64 specification for x86-64 `xmss_verify` plus the requested bindings wrappers. The
wrappers call `xmss_verify` through its GOT slot, so a specification with a wrapper has that slot. -/
def xmssX64ElfSpecFor (mode : WrapperMode) : X64ElfSpec where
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
  rodataSecs := [ (NativeRustcX64.roundConstantsLabel, roundConstsBytes) ]
  gotSyms :=
    match mode with
    | .none => [ Common.Memcpy.entryLabel, Common.Memset.entryLabel ]
    | .bool | .checked | .all =>
      [ Xmss.XmssVerify.entryLabel, Common.Memcpy.entryLabel, Common.Memset.entryLabel ]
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
confined correctness, write framing and System V ABI preservation of `xmss_verify`. -/
def VerifyConfinedOn [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64),
    StackOk initState xmssStackSize →
    BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) →
    ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState (xmssStackSize + retAddrSize) →
    ReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState (xmssStackSize + retAddrSize) →
    ReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList initState (xmssStackSize + retAddrSize) →
    ReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList initState (xmssStackSize + retAddrSize) →
    GotAt initState xmssStackSize [] ["memcpy", "memset"] →
    let allowedRegions := [
      (stackBottom initState xmssStackSize, xmssStackSize + retAddrSize),
      (reg initState .rdi, pkSize), (reg initState .rsi, msgSize), (reg initState .rdx, sigSize),
      (roundConstsAddr, roundConstsSize),
      (gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ (leafIndexOf (reg initState .rcx)) ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState xmssStackSize) xmssStackSize) ∧
        Saved confinedState finalState.data ∧
        finalState.data.zmms = confinedState.zmms ∧
        finalState.data.df = confinedState.df)
      ⟨confinedState, label NativeRustcX64.Xmss.XmssVerify.entryLabel⟩

/-- The conclusion of `WrapperBoolConfined` on the host `Host`, without its `Placed` hypotheses: the
confined correctness, write framing and System V ABI preservation of `xmss_verify_bool`. -/
def WrapperBoolConfinedOn [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64),
    StackOk initState wrapperStackSize →
    BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) →
    WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState →
    WrapperReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState →
    WrapperReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList initState →
    WrapperReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList initState →
    GotAt initState wrapperStackSize [] ["xmss_verify", "memcpy", "memset"] →
    let allowedRegions := [
      (stackBottom initState wrapperStackSize, wrapperStackSize + retAddrSize),
      (reg initState .rdi, pkSize), (reg initState .rsi, msgSize), (reg initState .rdx, sigSize),
      (roundConstsAddr, roundConstsSize),
      (gotAddr "xmss_verify", gotSlotSize), (gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ (leafIndexOf (reg initState .rcx)) ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState wrapperStackSize) wrapperStackSize) ∧
        Saved confinedState finalState.data ∧
        finalState.data.zmms = confinedState.zmms ∧
        finalState.data.df = confinedState.df)
      ⟨confinedState, label NativeRustcX64.Wrapper.XmssBool.entryLabel⟩

/-- The conclusion of `WrapperCheckedInvalid` on the host `Host`, without its `Placed` hypothesis:
`xmss_verify_checked` returns the error code of invalid arguments and changes no memory. -/
def WrapperCheckedInvalidOn [Host] : Prop :=
  ∀ (initState : MachineData) (retAddr : Int64) (errCode : Nat),
    (rspOf initState).toNat + 8 ≤ 2 ^ 64 →
    BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) →
    checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = some errCode →
    let allowedRegions := [(rspOf initState, retAddrSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = BitVec.ofNat 64 errCode ∧
        finalState.data.dmem = confinedState.dmem ∧
        Saved confinedState finalState.data ∧
        finalState.data.zmms = confinedState.zmms ∧
        finalState.data.df = confinedState.df)
      ⟨confinedState, label NativeRustcX64.Wrapper.XmssChecked.entryLabel⟩

/-- The conclusion of `WrapperCheckedValidConfined` on the host `Host`, without its `Placed`
hypotheses: the confined correctness, write framing and System V ABI preservation of
`xmss_verify_checked` on valid arguments. -/
def WrapperCheckedValidConfinedOn [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64) (leafWord : UInt64),
    checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = none →
    StackOk initState wrapperStackSize →
    BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) →
    BytesAt initState.dmem (rspOf initState + 8#64) (wordBytes leafWord) →
    NoWrap (rspOf initState + 8#64) 8 →
    WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState →
    WrapperReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState →
    WrapperReadOnlyBuf initState.dmem (reg initState .rdx) msgBytes.toList initState →
    WrapperReadOnlyBuf initState.dmem (reg initState .r8) sigBytes.toList initState →
    GotAt initState wrapperStackSize [] ["xmss_verify", "memcpy", "memset"] →
    let allowedRegions := [
      (stackBottom initState wrapperStackSize, wrapperStackSize + retAddrSize),
      (reg initState .rdi, pkSize), (reg initState .rdx, msgSize), (reg initState .r8, sigSize),
      (rspOf initState + 8#64, leafArgSize),
      (roundConstsAddr, roundConstsSize),
      (gotAddr "xmss_verify", gotSlotSize), (gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ (leafIndexOf leafWord.toBitVec) ⟨msgBytes⟩ ⟨sigBytes⟩ then 0 else 1) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState wrapperStackSize) wrapperStackSize) ∧
        Saved confinedState finalState.data ∧
        finalState.data.zmms = confinedState.zmms ∧
        finalState.data.df = confinedState.df)
      ⟨confinedState, label NativeRustcX64.Wrapper.XmssChecked.entryLabel⟩

/-- The wrapper theorems that a linked ELF of `mode` concludes on the host `Host`: for each wrapper
that `mode` includes, the conclusions of its confined theorems (`WrapperBoolConfinedOn` for
`xmss_verify_bool`, `WrapperCheckedInvalidOn` and `WrapperCheckedValidConfinedOn` for
`xmss_verify_checked`). -/
def WrapperTheoremsOn [Host] : WrapperMode → Prop
  | .none => True
  | .bool => WrapperBoolConfinedOn
  | .checked => WrapperCheckedInvalidOn ∧ WrapperCheckedValidConfinedOn
  | .all => WrapperBoolConfinedOn ∧ WrapperCheckedInvalidOn ∧ WrapperCheckedValidConfinedOn

/-- End-to-end linked-ELF statement for x86-64, for the wrappers of `mode`: for any ELF64 byte
array `elfBytes` and layout `lay` that `verifyX64Elf` accepts against `xmssX64ElfSpecFor mode`, the
`Host` that `mkX64Host` builds from the specification's proved programs and `lay` (at unshifted ELF
virtual addresses, `loadBias = 0`; a live `ET_DYN` load runs shifted by the loader's load bias)
puts the round constants' label at its address in `lay`, and satisfies the conclusions of
`VerifyConfined` (`VerifyConfinedOn`) and of the confined theorems of each wrapper that `mode`
includes (`WrapperTheoremsOn mode`).

The statement is a layout instance of those theorems. Its proof uses only the structural part of
acceptance (`verifyX64Elf_layout`): the `Host` holds the proved programs at the addresses of
`lay`, whatever `elfBytes` holds. That the bytes of `elfBytes` decode to these programs at these
addresses, and the `.rodata`, GOT and segment checks, are executable checks of
`verifyX64ElfBytes` that no theorem uses. -/
def LinkedElfVerifyConfined (mode : WrapperMode) : Prop :=
  ∀ (elfBytes : ByteArray) (lay : X64ElfLayout)
    (hok : verifyX64Elf (xmssX64ElfSpecFor mode) elfBytes lay = .ok ()),
    letI : Host := mkX64Host (xmssX64ElfSpecFor mode) lay (verifyX64Elf_structuralOk hok)
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    VerifyConfinedOn ∧ WrapperTheoremsOn mode

end XmssAsm.Statement.BinaryX64

end
