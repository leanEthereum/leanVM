module

public import SphincsAsm.Statement.X64
public import Elf.X64.BinaryBridge

/-!
# Linked-ELF binary verification statement for x86-64 leanSPHINCS

Specifies `sphincsX64ElfSpecFor` (the 6 proved core functions plus the bindings wrappers that a
`WrapperMode` selects, the 2 `.rodata` tables, the RELRO-protected GOT slots, hidden-symbol
`.dynsym` non-export, and the dead labels `NativeRustcX64.deadLabels`) and states
`LinkedElfVerifyConfined mode`: for any raw ELF64 `ByteArray` that the pure Lean validator
`verifyX64Elf` accepts, the constructed Kraken `Host` satisfies the conclusions of `VerifyConfined`
and of the confined theorems of the selected wrappers (`WrapperBoolConfined`,
`WrapperCheckedInvalid`, `WrapperCheckedValidConfined`).
-/

@[expose] public section

namespace SphincsAsm.Statement.BinaryX64

open NativeRustc NativeRustcX64 NativeRustcX64.BinaryBridge
open LeanVM.Protocol.KeccakHash SphincsAsm.Statement SphincsAsm.Statement.X64

/-- Which bindings wrappers to include in the linked x86-64 ELF specification. -/
inductive WrapperMode where
  | none
  | bool
  | checked
  | all
  deriving Repr, BEq, DecidableEq

/-- Binary ELF64 specification for x86-64 `sphincs_verify` plus the requested bindings wrappers. -/
def sphincsX64ElfSpecFor (mode : WrapperMode) : X64ElfSpec where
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
    [ (NativeRustcX64.roundConstantsLabel, roundConstsBytes),
      (NativeRustcX64.layerHeightsLabel, layerHeightsBytes) ]
  gotSyms :=
    match mode with
    | .none => [ Common.Memcpy.entryLabel, Common.Memset.entryLabel ]
    | .bool | .checked | .all =>
      [ Sphincs.SphincsVerify.entryLabel, Common.Memcpy.entryLabel, Common.Memset.entryLabel ]
  hiddenSyms :=
    let base :=
      match mode with
      | .none => [ Sphincs.SphincsVerify.entryLabel ]
      | .bool => [ Sphincs.SphincsVerify.entryLabel, Wrapper.Bool.entryLabel ]
      | .checked => [ Sphincs.SphincsVerify.entryLabel, Wrapper.Checked.entryLabel ]
      | .all => [ Sphincs.SphincsVerify.entryLabel, Wrapper.Bool.entryLabel, Wrapper.Checked.entryLabel ]
    base ++ base.map (fun s => "__leanvm_proved_" ++ s)
  allowExt := fun l => NativeRustcX64.deadLabels.contains l

/-- Binary ELF64 specification for x86-64 `sphincs_verify` (and optionally both bindings wrappers). -/
def sphincsX64ElfSpec (withWrappers : Bool := true) : X64ElfSpec :=
  sphincsX64ElfSpecFor (if withWrappers then .all else .none)

/-- The conclusion of `VerifyConfined` on the host `Host`, without its `Placed` hypotheses: the
confined correctness, write framing and System V ABI preservation of `sphincs_verify`. -/
def VerifyConfinedOn [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64),
    StackOk initState sphincsStackSize →
    BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) →
    ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState (sphincsStackSize + retAddrSize) →
    ReadOnlyBuf initState.dmem layerHeightsAddr layerHeightsBytes initState (sphincsStackSize + retAddrSize) →
    ReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState (sphincsStackSize + retAddrSize) →
    ReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList initState (sphincsStackSize + retAddrSize) →
    ReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList initState (sphincsStackSize + retAddrSize) →
    GotAt initState sphincsStackSize [] ["memcpy", "memset"] →
    let allowedRegions := [
      (stackBottom initState sphincsStackSize, sphincsStackSize + retAddrSize),
      (reg initState .rdi, pkSize), (reg initState .rsi, msgSize), (reg initState .rdx, sigSize),
      (roundConstsAddr, roundConstsSize), (layerHeightsAddr, layerHeightsSize),
      (gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = (if _root_.Sphincs.verifyWithKeccak
          (Native.SphincsVerifier.decodePk pkBytes.toList)
          (Native.SphincsVerifier.decodeMsg msgBytes.toList)
          (Native.SphincsVerifier.decodeSig sigBytes.toList) then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState sphincsStackSize) sphincsStackSize) ∧
        Saved confinedState finalState.data ∧
        finalState.data.zmms = confinedState.zmms ∧
        finalState.data.df = confinedState.df)
      ⟨confinedState, label NativeRustcX64.Sphincs.SphincsVerify.entryLabel⟩

/-- The conclusion of `WrapperBoolConfined` on the host `Host`, without its `Placed` hypotheses: the
confined correctness, write framing and System V ABI preservation of `sphincs_verify_bool`. -/
def WrapperBoolConfinedOn [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64),
    StackOk initState wrapperStackSize →
    BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) →
    WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState →
    WrapperReadOnlyBuf initState.dmem layerHeightsAddr layerHeightsBytes initState →
    WrapperReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState →
    WrapperReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList initState →
    WrapperReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList initState →
    GotAt initState wrapperStackSize [] ["sphincs_verify", "memcpy", "memset"] →
    let allowedRegions := [
      (stackBottom initState wrapperStackSize, wrapperStackSize + retAddrSize),
      (reg initState .rdi, pkSize), (reg initState .rsi, msgSize), (reg initState .rdx, sigSize),
      (roundConstsAddr, roundConstsSize), (layerHeightsAddr, layerHeightsSize),
      (gotAddr "sphincs_verify", gotSlotSize), (gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = (if _root_.Sphincs.verifyWithKeccak
          (Native.SphincsVerifier.decodePk pkBytes.toList)
          (Native.SphincsVerifier.decodeMsg msgBytes.toList)
          (Native.SphincsVerifier.decodeSig sigBytes.toList) then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState wrapperStackSize) wrapperStackSize) ∧
        Saved confinedState finalState.data ∧
        finalState.data.zmms = confinedState.zmms ∧
        finalState.data.df = confinedState.df)
      ⟨confinedState, label NativeRustcX64.Wrapper.Bool.entryLabel⟩

/-- The conclusion of `WrapperCheckedInvalid` on the host `Host`, without its `Placed` hypothesis:
`sphincs_verify_checked` returns the error code of invalid arguments and changes no memory. -/
def WrapperCheckedInvalidOn [Host] : Prop :=
  ∀ (initState : MachineData) (retAddr : Int64) (errCode : Nat),
    (rspOf initState).toNat + 8 ≤ 2 ^ 64 →
    BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) →
    Native.SphincsVerifier.checkedErrorCode (reg initState .rdi) (reg initState .rsi)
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
      ⟨confinedState, label NativeRustcX64.Wrapper.Checked.entryLabel⟩

/-- The conclusion of `WrapperCheckedValidConfined` on the host `Host`, without its `Placed`
hypotheses: the confined correctness, write framing and System V ABI preservation of
`sphincs_verify_checked` on valid arguments. -/
def WrapperCheckedValidConfinedOn [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64),
    Native.SphincsVerifier.checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = none →
    StackOk initState wrapperStackSize →
    BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) →
    WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState →
    WrapperReadOnlyBuf initState.dmem layerHeightsAddr layerHeightsBytes initState →
    WrapperReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState →
    WrapperReadOnlyBuf initState.dmem (reg initState .rdx) msgBytes.toList initState →
    WrapperReadOnlyBuf initState.dmem (reg initState .r8) sigBytes.toList initState →
    GotAt initState wrapperStackSize [] ["sphincs_verify", "memcpy", "memset"] →
    let allowedRegions := [
      (stackBottom initState wrapperStackSize, wrapperStackSize + retAddrSize),
      (reg initState .rdi, pkSize), (reg initState .rdx, msgSize), (reg initState .r8, sigSize),
      (roundConstsAddr, roundConstsSize), (layerHeightsAddr, layerHeightsSize),
      (gotAddr "sphincs_verify", gotSlotSize), (gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = (if _root_.Sphincs.verifyWithKeccak
          (Native.SphincsVerifier.decodePk pkBytes.toList)
          (Native.SphincsVerifier.decodeMsg msgBytes.toList)
          (Native.SphincsVerifier.decodeSig sigBytes.toList) then 0 else 1) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState wrapperStackSize) wrapperStackSize) ∧
        Saved confinedState finalState.data ∧
        finalState.data.zmms = confinedState.zmms ∧
        finalState.data.df = confinedState.df)
      ⟨confinedState, label NativeRustcX64.Wrapper.Checked.entryLabel⟩

/-- The wrapper theorems that a linked ELF of `mode` concludes on the host `Host`: for each wrapper
that `mode` includes, the conclusions of its confined theorems (`WrapperBoolConfinedOn` for
`sphincs_verify_bool`, `WrapperCheckedInvalidOn` and `WrapperCheckedValidConfinedOn` for
`sphincs_verify_checked`). -/
def WrapperTheoremsOn [Host] : WrapperMode → Prop
  | .none => True
  | .bool => WrapperBoolConfinedOn
  | .checked => WrapperCheckedInvalidOn ∧ WrapperCheckedValidConfinedOn
  | .all => WrapperBoolConfinedOn ∧ WrapperCheckedInvalidOn ∧ WrapperCheckedValidConfinedOn

/-- End-to-end linked-ELF statement for x86-64, for the wrappers of `mode`: for any ELF64 byte
array `elfBytes` and layout `lay` that `verifyX64Elf` accepts against `sphincsX64ElfSpecFor mode`,
the `Host` that `mkX64Host` builds from the specification's proved programs and `lay` (at unshifted
ELF virtual addresses, `loadBias = 0`; a live `ET_DYN` load runs shifted by the loader's load
bias) puts the `.rodata` labels at their addresses in `lay`, and satisfies the conclusions of
`VerifyConfined` (`VerifyConfinedOn`) and of the confined theorems of each wrapper that `mode`
includes (`WrapperTheoremsOn mode`).

The statement is a layout instance of those theorems. Its proof uses only the structural part of
acceptance (`verifyX64Elf_layout`): the `Host` holds the proved programs at the addresses of
`lay`, whatever `elfBytes` holds. That the bytes of `elfBytes` decode to these programs at these
addresses, and the `.rodata`, GOT and segment checks, are executable checks of
`verifyX64ElfBytes` that no theorem uses. -/
def LinkedElfVerifyConfined (mode : WrapperMode) : Prop :=
  ∀ (elfBytes : ByteArray) (lay : X64ElfLayout)
    (hok : verifyX64Elf (sphincsX64ElfSpecFor mode) elfBytes lay = .ok ()),
    letI : Host := mkX64Host (sphincsX64ElfSpecFor mode) lay (verifyX64Elf_structuralOk hok)
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    (layerHeightsAddr = (Int64.ofNat (lay.rodataAddrs.getD 1 0)).toBitVec) ∧
    VerifyConfinedOn ∧ WrapperTheoremsOn mode

end SphincsAsm.Statement.BinaryX64

end
