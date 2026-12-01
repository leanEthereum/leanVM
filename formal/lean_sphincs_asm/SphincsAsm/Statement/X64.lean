module

public import Statement.LeanSphincs
public import SphincsAsm.Statement.Decode
public import Elf.X64.ElfHost
public import Elf.X64.Basic
public import Elf.X64.Restrict
public import Elf.X64.Spec.Got
public import NativeRustcX64.Rodata.Names
public import NativeRustcX64.Code.Sphincs.SphincsVerify
public import NativeRustcX64.Code.Sphincs.SphincsVerify.Names
public import NativeRustcX64.Code.Common.Memcpy
public import NativeRustcX64.Code.Common.Memset
public import NativeRustcX64.Code.Common.KeccakF
public import NativeRustcX64.Code.Common.Update
public import NativeRustcX64.Code.Common.Finalize

/-!
# End-theorem statements for the x86-64 rustc-compiled leanSPHINCS verifier

Statement-only module defining `VerifyCorrect`, `VerifyConfined`, and `Theorems` for the
x86-64 `sphincs_verify` assembly over multi-section `ElfHost`. Imports no proof or `Sym`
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
  ∀ [ElfHost]
    {secVerify kVerify : Nat} (_hVerify : PlacedIn Sphincs.SphincsVerify.code secVerify kVerify)
    {secMemcpy kMemcpy : Nat} (_hMemcpy : PlacedIn Common.Memcpy.code secMemcpy kMemcpy)
    {secMemset kMemset : Nat} (_hMemset : PlacedIn Common.Memset.code secMemset kMemset)
    {secKeccakF kKeccakF : Nat} (_hKeccakF : PlacedIn Common.KeccakF.code secKeccakF kKeccakF)
    {secUpdate kUpdate : Nat} (_hUpdate : PlacedIn Common.Update.code secUpdate kUpdate)
    {secFinalize kFinalize : Nat} (_hFinalize : PlacedIn Common.Finalize.code secFinalize kFinalize)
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
    Eventually (elfStep1 ElfHost.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf initState + 8#64 ∧
        reg finalState.data .rax = (if _root_.Sphincs.verifyWithKeccak
          (Native.SphincsVerifier.decodePk pkBytes.toList)
          (Native.SphincsVerifier.decodeMsg msgBytes.toList)
          (Native.SphincsVerifier.decodeSig sigBytes.toList) then 1 else 0) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottom initState sphincsStackSize) sphincsStackSize) ∧
        Saved initState finalState.data)
      ⟨initState, label NativeRustcX64.Sphincs.SphincsVerify.entryLabel⟩

/-- Full correctness with every byte outside the declared stack, input, `.rodata`, and GOT regions unmapped. -/
def VerifyConfined : Prop :=
  ∀ [ElfHost]
    {secVerify kVerify : Nat} (_hVerify : PlacedIn Sphincs.SphincsVerify.code secVerify kVerify)
    {secMemcpy kMemcpy : Nat} (_hMemcpy : PlacedIn Common.Memcpy.code secMemcpy kMemcpy)
    {secMemset kMemset : Nat} (_hMemset : PlacedIn Common.Memset.code secMemset kMemset)
    {secKeccakF kKeccakF : Nat} (_hKeccakF : PlacedIn Common.KeccakF.code secKeccakF kKeccakF)
    {secUpdate kUpdate : Nat} (_hUpdate : PlacedIn Common.Update.code secUpdate kUpdate)
    {secFinalize kFinalize : Nat} (_hFinalize : PlacedIn Common.Finalize.code secFinalize kFinalize)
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
    Eventually (elfStep1 ElfHost.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf confinedState + 8#64 ∧
        reg finalState.data .rax = (if _root_.Sphincs.verifyWithKeccak
          (Native.SphincsVerifier.decodePk pkBytes.toList)
          (Native.SphincsVerifier.decodeMsg msgBytes.toList)
          (Native.SphincsVerifier.decodeSig sigBytes.toList) then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState sphincsStackSize) sphincsStackSize) ∧
        Saved confinedState finalState.data)
      ⟨confinedState, label NativeRustcX64.Sphincs.SphincsVerify.entryLabel⟩

/-- **The end theorems of the x86-64 leanSPHINCS machine-code verifier.** -/
structure Theorems : Prop where
  verifyCorrect : VerifyCorrect
  verifyConfined : VerifyConfined
  decode : DecodeTheorems

end SphincsAsm.Statement.X64

end
