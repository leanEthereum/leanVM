module

public import Statement.LeanSphincs
public import SphincsAsm.Statement.Decode
public import SphincsAsm.Statement.SufCmaBytes
public import Elf.X64.Basic
public import Elf.X64.Data
public import Elf.X64.Restrict
public import Elf.X64.Spec.Got
public import NativeRustcX64.Rodata.Names
public import NativeRustcX64.Code.Sphincs
public import NativeRustcX64.Code.Sphincs.SphincsVerify
public import NativeRustcX64.Code.Sphincs.SphincsVerify.Names
public import NativeRustcX64.Code.Common.Memcpy
public import NativeRustcX64.Code.Common.Memset
public import NativeRustcX64.Code.Common.KeccakF
public import NativeRustcX64.Code.Common.Update
public import NativeRustcX64.Code.Common.Finalize
public import NativeRustcX64.Wrapper.Code.Bool
public import NativeRustcX64.Wrapper.Code.Checked

/-!
# End-theorem statements for the x86-64 rustc-compiled leanSPHINCS verifier

Statement-only module defining `VerifyCorrect`, `VerifyConfined`, and `Theorems` for the
x86-64 `sphincs_verify` assembly over Kraken's `Host`. Imports no proof or `Sym`
modules. `SphincsAsm.X64` proves `SphincsAsm.X64.theorems_hold : Theorems` under Lean's
three standard axioms.
-/

@[expose] public section

namespace SphincsAsm.Statement.X64

open NativeRustc NativeRustcX64 LeanVM.Protocol.KeccakHash SphincsAsm.Statement

/-- Byte length of the three-entry `LAYER_HEIGHTS` table (`[8, 8, 10]` as 64-bit words). -/
abbrev layerHeightsSize : Nat := 24

/-- The 24 bytes of `LAYER_HEIGHTS` in `.rodata`. -/
abbrev layerHeightsBytes : List UInt8 := ([8, 8, 10] : List UInt64).flatMap wordBytes

/-- The 192 bytes of Keccak-f[1600] round constants in `.rodata`. -/
abbrev roundConstsBytes : List UInt8 := LeanVM.Parameters.keccakRC.flatMap wordBytes

/-- Byte length of the 24 Keccak-f[1600] round constants (192 bytes). -/
abbrev roundConstsSize : Nat := roundConstsBytes.length

/-- Byte length of the x86-64 return address pushed at entry RSP. -/
abbrev retAddrSize : Nat := 8

/-- Byte length of a single 64-bit GOT slot. -/
abbrev gotSlotSize : Nat := 8

/-- Total stack bytes below entry RSP used by `sphincs_verify` and its callees (22,304 bytes). -/
abbrev sphincsStackSize : Nat := 22304

/-- Address of the Keccak round constants table in `.rodata`. -/
abbrev roundConstsAddr [Labels] : BitVec 64 := (label NativeRustcX64.roundConstantsLabel).toBitVec

/-- Address of the `LAYER_HEIGHTS` table in `.rodata`. -/
abbrev layerHeightsAddr [Labels] : BitVec 64 := (label NativeRustcX64.layerHeightsLabel).toBitVec

/-- Lowest address of the `stackSize`-byte stack frame below entry RSP. -/
abbrev stackBottom (m : MachineData) (stackSize : Nat) : BitVec 64 :=
  rspOf m - BitVec.ofNat 64 stackSize

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the entry stack span. -/
def ReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) (stackSpan : Nat) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottom initState sphincsStackSize) stackSpan

/-- Functional correctness, write framing, and System V ABI preservation of x86-64 `sphincs_verify`. -/
def VerifyCorrect : Prop :=
  ∀ [Host]
    {kVerify : Nat} (_hVerify : Placed Sphincs.SphincsVerify.code kVerify)
    {kMemcpy : Nat} (_hMemcpy : Placed Common.Memcpy.code kMemcpy)
    {kMemset : Nat} (_hMemset : Placed Common.Memset.code kMemset)
    {kKeccakF : Nat} (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    {kUpdate : Nat} (_hUpdate : Placed Common.Update.code kUpdate)
    {kFinalize : Nat} (_hFinalize : Placed Common.Finalize.code kFinalize)
    (pkBytes : Vector UInt8 pkSize)
    (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (retAddr : Int64)
    (_hStackOk : StackOk initState sphincsStackSize)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes
      initState (sphincsStackSize + retAddrSize))
    (_hLayerHeights : ReadOnlyBuf initState.dmem layerHeightsAddr layerHeightsBytes
      initState (sphincsStackSize + retAddrSize))
    (_hPkBuf : ReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList
      initState (sphincsStackSize + retAddrSize))
    (_hMsgBuf : ReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList
      initState (sphincsStackSize + retAddrSize))
    (_hSigBuf : ReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList
      initState (sphincsStackSize + retAddrSize))
    (_hGotSlots : GotAt initState sphincsStackSize [] ["memcpy", "memset"]),
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf initState + 8#64 ∧
        reg finalState.data .rax = (if _root_.Sphincs.verifyWithKeccak
          (Native.SphincsVerifier.decodePk pkBytes.toList)
          (Native.SphincsVerifier.decodeMsg msgBytes.toList)
          (Native.SphincsVerifier.decodeSig sigBytes.toList) then 1 else 0) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottom initState sphincsStackSize) sphincsStackSize) ∧
        Saved initState finalState.data ∧
        finalState.data.zmms = initState.zmms ∧
        finalState.data.df = initState.df)
      ⟨initState, label NativeRustcX64.Sphincs.SphincsVerify.entryLabel⟩

/-- Full correctness with every byte outside the declared stack, input, `.rodata`, and GOT regions unmapped. -/
def VerifyConfined : Prop :=
  ∀ [Host]
    {kVerify : Nat} (_hVerify : Placed Sphincs.SphincsVerify.code kVerify)
    {kMemcpy : Nat} (_hMemcpy : Placed Common.Memcpy.code kMemcpy)
    {kMemset : Nat} (_hMemset : Placed Common.Memset.code kMemset)
    {kKeccakF : Nat} (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    {kUpdate : Nat} (_hUpdate : Placed Common.Update.code kUpdate)
    {kFinalize : Nat} (_hFinalize : Placed Common.Finalize.code kFinalize)
    (pkBytes : Vector UInt8 pkSize)
    (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (retAddr : Int64)
    (_hStackOk : StackOk initState sphincsStackSize)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes
      initState (sphincsStackSize + retAddrSize))
    (_hLayerHeights : ReadOnlyBuf initState.dmem layerHeightsAddr layerHeightsBytes
      initState (sphincsStackSize + retAddrSize))
    (_hPkBuf : ReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList
      initState (sphincsStackSize + retAddrSize))
    (_hMsgBuf : ReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList
      initState (sphincsStackSize + retAddrSize))
    (_hSigBuf : ReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList
      initState (sphincsStackSize + retAddrSize))
    (_hGotSlots : GotAt initState sphincsStackSize [] ["memcpy", "memset"]),
    let allowedRegions := [
      (stackBottom initState sphincsStackSize, sphincsStackSize + retAddrSize),
      (reg initState .rdi, pkSize), (reg initState .rsi, msgSize), (reg initState .rdx, sigSize),
      (roundConstsAddr, roundConstsSize),
      (layerHeightsAddr, layerHeightsSize),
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

/-- Total stack bytes below entry RSP used by the x86-64 wrappers (`16 + 22304 = 22320`). -/
abbrev wrapperStackSize : Nat := 16 + sphincsStackSize

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the wrapper's entry stack span. -/
def WrapperReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottom initState wrapperStackSize) (wrapperStackSize + retAddrSize)

/-- Confinement, correctness, ABI, `zmms`, and `df` preservation of x86-64 `sphincs_verify_bool`. -/
def WrapperBoolConfined : Prop :=
  ∀ [Host]
    {kBool kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize : Nat}
    (_hBool : Placed NativeRustcX64.Wrapper.Bool.code kBool)
    (_hVerify : Placed Sphincs.SphincsVerify.code kVerify)
    (_hMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hMemset : Placed Common.Memset.code kMemset)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hUpdate : Placed Common.Update.code kUpdate)
    (_hFinalize : Placed Common.Finalize.code kFinalize)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64)
    (_hStackOk : StackOk initState wrapperStackSize)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (_hLayerHeights : WrapperReadOnlyBuf initState.dmem layerHeightsAddr layerHeightsBytes initState)
    (_hPkBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState)
    (_hMsgBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList initState)
    (_hSigBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList initState)
    (_hGotSlots : GotAt initState wrapperStackSize [] ["sphincs_verify", "memcpy", "memset"]),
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

/-- Invalid pointer/length rejection by x86-64 `sphincs_verify_checked`, confined to only the 8-byte return address at `RSP`. -/
def WrapperCheckedInvalid : Prop :=
  ∀ [Host]
    {kChk : Nat} (_hChk : Placed NativeRustcX64.Wrapper.Checked.code kChk)
    (initState : MachineData) (retAddr : Int64) (errCode : Nat)
    (_hsp8 : (rspOf initState).toNat + 8 ≤ 2 ^ 64)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hErr : Native.SphincsVerifier.checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = some errCode),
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

/-- Valid pointer/length execution of x86-64 `sphincs_verify_checked`, composed with `verify_confined`. -/
def WrapperCheckedValidConfined : Prop :=
  ∀ [Host]
    {kChk kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize : Nat}
    (_hChk : Placed NativeRustcX64.Wrapper.Checked.code kChk)
    (_hVerify : Placed Sphincs.SphincsVerify.code kVerify)
    (_hMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hMemset : Placed Common.Memset.code kMemset)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hUpdate : Placed Common.Update.code kUpdate)
    (_hFinalize : Placed Common.Finalize.code kFinalize)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64)
    (_hValid : Native.SphincsVerifier.checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = none)
    (_hStackOk : StackOk initState wrapperStackSize)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (_hLayerHeights : WrapperReadOnlyBuf initState.dmem layerHeightsAddr layerHeightsBytes initState)
    (_hPkBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState)
    (_hMsgBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdx) msgBytes.toList initState)
    (_hSigBuf : WrapperReadOnlyBuf initState.dmem (reg initState .r8) sigBytes.toList initState)
    (_hGotSlots : GotAt initState wrapperStackSize [] ["sphincs_verify", "memcpy", "memset"]),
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

/-- Full-memory correctness, write framing, ABI, `zmms`, and `df` preservation of x86-64 `sphincs_verify_bool`. -/
def WrapperBoolCorrect : Prop :=
  ∀ [Host]
    {kBool kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize : Nat}
    (_hBool : Placed NativeRustcX64.Wrapper.Bool.code kBool)
    (_hVerify : Placed Sphincs.SphincsVerify.code kVerify)
    (_hMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hMemset : Placed Common.Memset.code kMemset)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hUpdate : Placed Common.Update.code kUpdate)
    (_hFinalize : Placed Common.Finalize.code kFinalize)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64)
    (_hStackOk : StackOk initState wrapperStackSize)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (_hLayerHeights : WrapperReadOnlyBuf initState.dmem layerHeightsAddr layerHeightsBytes initState)
    (_hPkBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState)
    (_hMsgBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList initState)
    (_hSigBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList initState)
    (_hGotSlots : GotAt initState wrapperStackSize [] ["sphincs_verify", "memcpy", "memset"]),
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf initState + 8#64 ∧
        reg finalState.data .rax = (if _root_.Sphincs.verifyWithKeccak
          (Native.SphincsVerifier.decodePk pkBytes.toList)
          (Native.SphincsVerifier.decodeMsg msgBytes.toList)
          (Native.SphincsVerifier.decodeSig sigBytes.toList) then 1 else 0) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottom initState wrapperStackSize) wrapperStackSize) ∧
        Saved initState finalState.data ∧
        finalState.data.zmms = initState.zmms ∧
        finalState.data.df = initState.df)
      ⟨initState, label NativeRustcX64.Wrapper.Bool.entryLabel⟩

/-- Full-memory invalid pointer/length rejection by x86-64 `sphincs_verify_checked`. -/
def WrapperCheckedInvalidCorrect : Prop :=
  ∀ [Host]
    {kChk : Nat} (_hChk : Placed NativeRustcX64.Wrapper.Checked.code kChk)
    (initState : MachineData) (retAddr : Int64) (errCode : Nat)
    (_hsp8 : (rspOf initState).toNat + 8 ≤ 2 ^ 64)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hErr : Native.SphincsVerifier.checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = some errCode),
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf initState + 8#64 ∧
        reg finalState.data .rax = BitVec.ofNat 64 errCode ∧
        SameOutside initState.dmem finalState.data.dmem (fun _ => False) ∧
        Saved initState finalState.data ∧
        finalState.data.zmms = initState.zmms ∧
        finalState.data.df = initState.df)
      ⟨initState, label NativeRustcX64.Wrapper.Checked.entryLabel⟩

/-- Full-memory valid pointer/length execution of x86-64 `sphincs_verify_checked`. -/
def WrapperCheckedValidCorrect : Prop :=
  ∀ [Host]
    {kChk kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize : Nat}
    (_hChk : Placed NativeRustcX64.Wrapper.Checked.code kChk)
    (_hVerify : Placed Sphincs.SphincsVerify.code kVerify)
    (_hMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hMemset : Placed Common.Memset.code kMemset)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hUpdate : Placed Common.Update.code kUpdate)
    (_hFinalize : Placed Common.Finalize.code kFinalize)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64)
    (_hValid : Native.SphincsVerifier.checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = none)
    (_hStackOk : StackOk initState wrapperStackSize)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (_hLayerHeights : WrapperReadOnlyBuf initState.dmem layerHeightsAddr layerHeightsBytes initState)
    (_hPkBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState)
    (_hMsgBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdx) msgBytes.toList initState)
    (_hSigBuf : WrapperReadOnlyBuf initState.dmem (reg initState .r8) sigBytes.toList initState)
    (_hGotSlots : GotAt initState wrapperStackSize [] ["sphincs_verify", "memcpy", "memset"]),
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf initState + 8#64 ∧
        reg finalState.data .rax = (if _root_.Sphincs.verifyWithKeccak
          (Native.SphincsVerifier.decodePk pkBytes.toList)
          (Native.SphincsVerifier.decodeMsg msgBytes.toList)
          (Native.SphincsVerifier.decodeSig sigBytes.toList) then 0 else 1) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottom initState wrapperStackSize) wrapperStackSize) ∧
        Saved initState finalState.data ∧
        finalState.data.zmms = initState.zmms ∧
        finalState.data.df = initState.df)
      ⟨initState, label NativeRustcX64.Wrapper.Checked.entryLabel⟩

/-- **The end theorems of the x86-64 leanSPHINCS machine-code verifier and bindings wrappers.** -/
structure Theorems : Prop where
  verifyCorrect : VerifyCorrect
  verifyConfined : VerifyConfined
  rcData : dataAt NativeRustcX64.roundConstantsLabel Sphincs.rodata = some roundConstsBytes
  lhData : dataAt NativeRustcX64.layerHeightsLabel Sphincs.rodata = some layerHeightsBytes
  wrapperBoolConfined : WrapperBoolConfined
  wrapperBoolCorrect : WrapperBoolCorrect
  wrapperCheckedInvalid : WrapperCheckedInvalid
  wrapperCheckedInvalidCorrect : WrapperCheckedInvalidCorrect
  wrapperCheckedValidConfined : WrapperCheckedValidConfined
  wrapperCheckedValidCorrect : WrapperCheckedValidCorrect
  decode : DecodeTheorems
  byteSufCmaLift : ByteSufCmaLift

end SphincsAsm.Statement.X64

end
