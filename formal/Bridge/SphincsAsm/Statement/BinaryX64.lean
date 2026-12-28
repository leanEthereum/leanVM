module

public import Bridge.SphincsAsm.Statement.X64
public import Bridge.Elf.X64.BinaryBridge

/-!
# Linked-ELF binary verification statement for x86-64 leanSPHINCS

Specifies `sphincsX64ElfSpecFor` (the 9 proved core functions plus the bindings wrappers that a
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
    [ (NativeRustcX64.roundConstantsLabel, roundConstsBytes) ]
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
confined correctness, write framing and System V ABI preservation of `sphincs_verify`.
`ends` says how the call ends at the return address. -/
def VerifyConfinedOnBy (ends : CallEnd) [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64),
    StackOk initState sphincsStackSize →
    BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) →
    ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState (sphincsStackSize + retAddrSize) →
    ReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState (sphincsStackSize + retAddrSize) →
    ReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList initState (sphincsStackSize + retAddrSize) →
    ReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList initState (sphincsStackSize + retAddrSize) →
    GotAt initState sphincsStackSize [] ["memcpy", "memset"] →
    let allowedRegions := [
      (stackBottom initState sphincsStackSize, sphincsStackSize + retAddrSize),
      (reg initState .rdi, pkSize), (reg initState .rsi, msgSize), (reg initState .rdx, sigSize),
      (roundConstsAddr, roundConstsSize),
      (gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    ends retAddr
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = (if _root_.Sphincs.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState sphincsStackSize) sphincsStackSize) ∧
        Saved confinedState finalState.data ∧
        finalState.data.zmms = confinedState.zmms ∧
        finalState.data.df = confinedState.df)
      ⟨confinedState, label NativeRustcX64.Sphincs.SphincsVerify.entryLabel⟩

/-- `VerifyConfinedOnBy` of a run that reaches the return address (`Reaches`). -/
def VerifyConfinedOn [Host] : Prop := VerifyConfinedOnBy Reaches

/-- `VerifyConfinedOnBy` of a call that returns (`ReturnsFrom`): with the return address outside
`verifyCodes`, the run stays in that code until it leaves it there. -/
def VerifyConfinedReturnsOn [Host] : Prop :=
  VerifyConfinedOnBy (ReturnsFrom verifyCodes)

/-- The conclusion of `WrapperBoolConfined` on the host `Host`, without its `Placed` hypotheses: the
confined correctness, write framing and System V ABI preservation of `sphincs_verify_bool`.
`ends` says how the call ends at the return address. -/
def WrapperBoolConfinedOnBy (ends : CallEnd) [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64),
    StackOk initState wrapperStackSize →
    BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) →
    WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState →
    WrapperReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState →
    WrapperReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList initState →
    WrapperReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList initState →
    GotAt initState wrapperStackSize [] ["sphincs_verify", "memcpy", "memset"] →
    let allowedRegions := [
      (stackBottom initState wrapperStackSize, wrapperStackSize + retAddrSize),
      (reg initState .rdi, pkSize), (reg initState .rsi, msgSize), (reg initState .rdx, sigSize),
      (roundConstsAddr, roundConstsSize),
      (gotAddr "sphincs_verify", gotSlotSize), (gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    ends retAddr
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = (if _root_.Sphincs.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState wrapperStackSize) wrapperStackSize) ∧
        Saved confinedState finalState.data ∧
        finalState.data.zmms = confinedState.zmms ∧
        finalState.data.df = confinedState.df)
      ⟨confinedState, label NativeRustcX64.Wrapper.Bool.entryLabel⟩

/-- `WrapperBoolConfinedOnBy` of a run that reaches the return address (`Reaches`). -/
def WrapperBoolConfinedOn [Host] : Prop := WrapperBoolConfinedOnBy Reaches

/-- `WrapperBoolConfinedOnBy` of a call that returns (`ReturnsFrom`): with the return address outside
the wrapper and `verifyCodes`, the run stays in that code until it leaves it there. -/
def WrapperBoolConfinedReturnsOn [Host] : Prop :=
  WrapperBoolConfinedOnBy (ReturnsFrom (NativeRustcX64.Wrapper.Bool.code :: verifyCodes))

/-- The conclusion of `WrapperCheckedInvalid` on the host `Host`, without its `Placed` hypothesis:
`sphincs_verify_checked` returns the error code of invalid arguments and changes no memory.
`ends` says how the call ends at the return address. -/
def WrapperCheckedInvalidOnBy (ends : CallEnd) [Host] : Prop :=
  ∀ (initState : MachineData) (retAddr : Int64) (errCode : Nat),
    (rspOf initState).toNat + 8 ≤ 2 ^ 64 →
    BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) →
    Native.SphincsVerifier.checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = some errCode →
    let allowedRegions := [(rspOf initState, retAddrSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    ends retAddr
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = BitVec.ofNat 64 errCode ∧
        finalState.data.dmem = confinedState.dmem ∧
        Saved confinedState finalState.data ∧
        finalState.data.zmms = confinedState.zmms ∧
        finalState.data.df = confinedState.df)
      ⟨confinedState, label NativeRustcX64.Wrapper.Checked.entryLabel⟩

/-- `WrapperCheckedInvalidOnBy` of a run that reaches the return address (`Reaches`). -/
def WrapperCheckedInvalidOn [Host] : Prop := WrapperCheckedInvalidOnBy Reaches

/-- `WrapperCheckedInvalidOnBy` of a call that returns (`ReturnsFrom`): with the return address outside
the wrapper, the run stays in that code until it leaves it there. -/
def WrapperCheckedInvalidReturnsOn [Host] : Prop :=
  WrapperCheckedInvalidOnBy (ReturnsFrom [NativeRustcX64.Wrapper.Checked.code])

/-- The conclusion of `WrapperCheckedValidConfined` on the host `Host`, without its `Placed`
hypotheses: the confined correctness, write framing and System V ABI preservation of
`sphincs_verify_checked` on valid arguments.
`ends` says how the call ends at the return address. -/
def WrapperCheckedValidConfinedOnBy (ends : CallEnd) [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64),
    Native.SphincsVerifier.checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = none →
    StackOk initState wrapperStackSize →
    BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) →
    WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState →
    WrapperReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState →
    WrapperReadOnlyBuf initState.dmem (reg initState .rdx) msgBytes.toList initState →
    WrapperReadOnlyBuf initState.dmem (reg initState .r8) sigBytes.toList initState →
    GotAt initState wrapperStackSize [] ["sphincs_verify", "memcpy", "memset"] →
    let allowedRegions := [
      (stackBottom initState wrapperStackSize, wrapperStackSize + retAddrSize),
      (reg initState .rdi, pkSize), (reg initState .rdx, msgSize), (reg initState .r8, sigSize),
      (roundConstsAddr, roundConstsSize),
      (gotAddr "sphincs_verify", gotSlotSize), (gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    ends retAddr
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = (if _root_.Sphincs.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 0 else 1) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState wrapperStackSize) wrapperStackSize) ∧
        Saved confinedState finalState.data ∧
        finalState.data.zmms = confinedState.zmms ∧
        finalState.data.df = confinedState.df)
      ⟨confinedState, label NativeRustcX64.Wrapper.Checked.entryLabel⟩

/-- `WrapperCheckedValidConfinedOnBy` of a run that reaches the return address (`Reaches`). -/
def WrapperCheckedValidConfinedOn [Host] : Prop := WrapperCheckedValidConfinedOnBy Reaches

/-- `WrapperCheckedValidConfinedOnBy` of a call that returns (`ReturnsFrom`): with the return address outside
the wrapper and `verifyCodes`, the run stays in that code until it leaves it there. -/
def WrapperCheckedValidConfinedReturnsOn [Host] : Prop :=
  WrapperCheckedValidConfinedOnBy (ReturnsFrom (NativeRustcX64.Wrapper.Checked.code :: verifyCodes))

/-- The wrapper theorems that a linked ELF of `mode` concludes on the host `Host`: for each wrapper
that `mode` includes, the conclusions of its confined theorems (`WrapperBoolConfinedOn` for
`sphincs_verify_bool`, `WrapperCheckedInvalidOn` and `WrapperCheckedValidConfinedOn` for
`sphincs_verify_checked`). -/
def WrapperTheoremsOn [Host] : WrapperMode → Prop
  | .none => True
  | .bool => WrapperBoolConfinedOn
  | .checked => WrapperCheckedInvalidOn ∧ WrapperCheckedValidConfinedOn
  | .all => WrapperBoolConfinedOn ∧ WrapperCheckedInvalidOn ∧ WrapperCheckedValidConfinedOn

/-- `WrapperTheoremsOn` of calls that return: the same conclusions with `ReturnsFrom`. -/
def WrapperTheoremsReturnOn [Host] : WrapperMode → Prop
  | .none => True
  | .bool => WrapperBoolConfinedReturnsOn
  | .checked => WrapperCheckedInvalidReturnsOn ∧ WrapperCheckedValidConfinedReturnsOn
  | .all => WrapperBoolConfinedReturnsOn ∧ WrapperCheckedInvalidReturnsOn ∧ WrapperCheckedValidConfinedReturnsOn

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
    VerifyConfinedOn ∧ WrapperTheoremsOn mode

/-- `LinkedElfVerifyConfined` of calls that return: on the same host, `sphincs_verify` and each
wrapper that `mode` includes, entered with a return address outside the functions the call runs, stay in
them until they return (`ReturnsFrom`). -/
def LinkedElfVerifyReturns (mode : WrapperMode) : Prop :=
  ∀ (elfBytes : ByteArray) (lay : X64ElfLayout)
    (hok : verifyX64Elf (sphincsX64ElfSpecFor mode) elfBytes lay = .ok ()),
    letI : Host := mkX64Host (sphincsX64ElfSpecFor mode) lay (verifyX64Elf_structuralOk hok)
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    VerifyConfinedReturnsOn ∧ WrapperTheoremsReturnOn mode

end SphincsAsm.Statement.BinaryX64

end
