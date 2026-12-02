module

public import SphincsAsm.Statement.X64
public import Elf.X64.BinaryBridge

/-!
# Linked-ELF binary verification statement for x86-64 leanSPHINCS

Specifies `sphincsX64ElfSpec` (all 6 verified core functions plus the 2 pinned bindings wrappers,
the 2 `.rodata` tables, the 3 RELRO-protected GOT slots, and hidden-symbol `.dynsym` non-export)
and states `LinkedElfVerifyConfined`: any raw ELF64 `ByteArray` accepted by the pure Lean decoder
`verifyX64Elf` satisfies the full machine-code confinement and ABI-preservation theorems
(`VerifyConfined`, `WrapperBoolConfined`, `WrapperCheckedInvalid`, `WrapperCheckedValidConfined`)
on the constructed Kraken `Host`.
-/

@[expose] public section

namespace SphincsAsm.Statement.BinaryX64

open NativeRustc NativeRustcX64 NativeRustcX64.BinaryBridge
open LeanVM.Protocol.KeccakHash SphincsAsm.Statement SphincsAsm.Statement.X64

/-- Unreachable Rust panic stubs permitted to remain external in x86-64 code sections.
Never includes any internal branch label, verified function, `.rodata` table, or GOT slot. -/
def sphincsX64DeadLabels : List Kraken.Label :=
  [ "_RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt",
    "_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail" ]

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
  allowExt := fun l => sphincsX64DeadLabels.contains l

/-- Binary ELF64 specification for x86-64 `sphincs_verify` (and optionally both bindings wrappers). -/
def sphincsX64ElfSpec (withWrappers : Bool := true) : X64ElfSpec :=
  sphincsX64ElfSpecFor (if withWrappers then .all else .none)

/-- End-to-end linked-ELF theorem statement for x86-64: for ANY raw ELF64 byte array certified by
the pure Lean validator `verifyX64Elf`, the constructed `Host` (at unshifted ELF virtual
addresses, `loadBias = 0`; live `ET_DYN` execution runs shifted by an ASLR load bias) satisfies:
- exact `Placed` for all 8 functions (`sphincs_verify`, 5 callees, `sphincs_verify_bool`,
  `sphincs_verify_checked`),
- exact `.rodata` label resolution to the linked ELF virtual addresses,
- exact GOT slot resolution to `lay.lookupGot`, and
- full confined functional correctness, write framing, and System V ABI + `zmms`/`df` preservation
  for `sphincs_verify`, `sphincs_verify_bool`, and `sphincs_verify_checked` (valid and invalid).

Note on trust boundary: `verifyX64Elf_sound` proves the structural `Host`/`Placed`/`.rodata`/
`gotSlot` properties from `lay.structuralOk`, while the byte-to-AST correspondence between
`elfBytes` and `spec.codeFns` is enforced by the read-trusted executable validator
`verifyX64ElfBytes`. -/
def LinkedElfVerifyConfined : Prop :=
  ∀ (elfBytes : ByteArray) (lay : X64ElfLayout)
    (hok : verifyX64Elf (sphincsX64ElfSpec true) elfBytes lay = .ok ()),
    letI : Host := mkX64Host (sphincsX64ElfSpec true) lay (verifyX64Elf_structuralOk hok)
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    (layerHeightsAddr = (Int64.ofNat (lay.rodataAddrs.getD 1 0)).toBitVec) ∧
    (∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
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
        ⟨confinedState, label NativeRustcX64.Sphincs.SphincsVerify.entryLabel⟩) ∧
    (∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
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
        ⟨confinedState, label NativeRustcX64.Wrapper.Bool.entryLabel⟩) ∧
    (∀ (initState : MachineData) (retAddr : Int64) (errCode : Nat),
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
        ⟨confinedState, label NativeRustcX64.Wrapper.Checked.entryLabel⟩) ∧
    (∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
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
        ⟨confinedState, label NativeRustcX64.Wrapper.Checked.entryLabel⟩)

end SphincsAsm.Statement.BinaryX64

end
