module

public import Statement.LeanXmss
public import XmssAsm.Statement.Sizes
public import Elf.X64.Basic
public import Elf.X64.Data
public import Elf.X64.Restrict
public import Elf.X64.Spec.Got
public import NativeRustcX64.Rodata.Names
public import NativeRustcX64.Code.Xmss
public import NativeRustcX64.Code.Xmss.XmssVerify
public import NativeRustcX64.Code.Xmss.XmssVerify.Names
public import NativeRustcX64.Code.Common.Program
public import NativeRustcX64.Code.Common.Memcpy
public import NativeRustcX64.Code.Common.Memset
public import NativeRustcX64.Code.Common.KeccakF
public import NativeRustcX64.Code.Common.Update
public import NativeRustcX64.Code.Common.Finalize
public import NativeRustcX64.Code.Common.Hash
public import NativeRustcX64.Wrapper.Code.XmssBool
public import NativeRustcX64.Wrapper.Code.XmssChecked

/-!
# End-theorem statements for the x86-64 rustc-compiled leanXMSS verifier

Statement-only module defining `VerifyCorrect`, `VerifyConfined`, the statements of the bindings
wrappers `xmss_verify_bool` and `xmss_verify_checked`, and `Theorems` for the x86-64 `xmss_verify`
assembly over Kraken's `Host`. Imports no proof or `Sym` modules.
`XmssAsm.X64` proves `XmssAsm.X64.theorems_hold : Theorems` under Lean's three standard axioms.
-/

@[expose] public section

namespace XmssAsm.Statement.X64

open NativeRustc NativeRustcX64 LeanVM.Protocol.KeccakHash XmssAsm.Statement

/-- The bytes rustc's assembly holds at the Keccak round-constants label, in the shared functions'
program. -/
abbrev roundConstsBytes : List UInt8 :=
  tableAt NativeRustcX64.roundConstantsLabel Common.rodata

/-- Byte length of the Keccak-f[1600] round constants table. -/
abbrev roundConstsSize : Nat := roundConstsBytes.length

/-- Byte length of the x86-64 return address pushed at entry RSP. -/
abbrev retAddrSize : Nat := 8

/-- Byte length of a single 64-bit GOT slot. -/
abbrev gotSlotSize : Nat := 8

/-- Byte length of the stack word at `RSP + 8` that holds `xmss_verify_checked`'s seventh argument,
the leaf index. -/
abbrev leafArgSize : Nat := 8

/-- Total stack bytes below entry RSP used by `xmss_verify` and its callees. -/
abbrev xmssStackSize : Nat := 7328

/-- Address of the Keccak round constants table in `.rodata`. -/
abbrev roundConstsAddr [Labels] : BitVec 64 := (label NativeRustcX64.roundConstantsLabel).toBitVec

/-- Lowest address of the `stackSize`-byte stack frame below entry RSP. -/
abbrev stackBottom (m : MachineData) (stackSize : Nat) : BitVec 64 :=
  rspOf m - BitVec.ofNat 64 stackSize

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the entry stack span. -/
def ReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) (stackSpan : Nat) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottom initState xmssStackSize) stackSpan

/-- Functional correctness, write framing, and System V ABI preservation of x86-64 `xmss_verify`. -/
def VerifyCorrect : Prop :=
  ∀ [Host]
    {kVerify : Nat} (_hVerify : Placed Xmss.XmssVerify.code kVerify)
    {kMemcpy : Nat} (_hMemcpy : Placed Common.Memcpy.code kMemcpy)
    {kMemset : Nat} (_hMemset : Placed Common.Memset.code kMemset)
    {kKeccakF : Nat} (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    {kUpdate : Nat} (_hUpdate : Placed Common.Update.code kUpdate)
    {kFinalize : Nat} (_hFinalize : Placed Common.Finalize.code kFinalize)
    {kHash : Nat} (_hHash : Placed Common.Hash.code kHash)
    (pkBytes : Vector UInt8 pkSize)
    (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (retAddr : Int64)
    (_hStackOk : StackOk initState xmssStackSize)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes
      initState (xmssStackSize + retAddrSize))
    (_hPkBuf : ReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList
      initState (xmssStackSize + retAddrSize))
    (_hMsgBuf : ReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList
      initState (xmssStackSize + retAddrSize))
    (_hSigBuf : ReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList
      initState (xmssStackSize + retAddrSize))
    (_hGotSlots : GotAt initState xmssStackSize [] ["memcpy", "memset"]),
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf initState + 8#64 ∧
        reg finalState.data .rax = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ (leafIndexOf (reg initState .rcx)) ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottom initState xmssStackSize) xmssStackSize) ∧
        Saved initState finalState.data ∧
        finalState.data.zmms = initState.zmms ∧
        finalState.data.df = initState.df)
      ⟨initState, label NativeRustcX64.Xmss.XmssVerify.entryLabel⟩

/-- Full correctness with every byte outside the declared stack, input, `.rodata`, and GOT regions unmapped. -/
def VerifyConfined : Prop :=
  ∀ [Host]
    {kVerify : Nat} (_hVerify : Placed Xmss.XmssVerify.code kVerify)
    {kMemcpy : Nat} (_hMemcpy : Placed Common.Memcpy.code kMemcpy)
    {kMemset : Nat} (_hMemset : Placed Common.Memset.code kMemset)
    {kKeccakF : Nat} (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    {kUpdate : Nat} (_hUpdate : Placed Common.Update.code kUpdate)
    {kFinalize : Nat} (_hFinalize : Placed Common.Finalize.code kFinalize)
    {kHash : Nat} (_hHash : Placed Common.Hash.code kHash)
    (pkBytes : Vector UInt8 pkSize)
    (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (retAddr : Int64)
    (_hStackOk : StackOk initState xmssStackSize)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes
      initState (xmssStackSize + retAddrSize))
    (_hPkBuf : ReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList
      initState (xmssStackSize + retAddrSize))
    (_hMsgBuf : ReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList
      initState (xmssStackSize + retAddrSize))
    (_hSigBuf : ReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList
      initState (xmssStackSize + retAddrSize))
    (_hGotSlots : GotAt initState xmssStackSize [] ["memcpy", "memset"]),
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

/-- Total stack bytes below entry RSP used by the x86-64 wrappers. -/
abbrev wrapperStackSize : Nat := 16 + xmssStackSize

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the wrapper's entry stack span. -/
def WrapperReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottom initState wrapperStackSize) (wrapperStackSize + retAddrSize)

/-- Confinement, correctness, ABI, `zmms`, and `df` preservation of x86-64 `xmss_verify_bool`. -/
def WrapperBoolConfined : Prop :=
  ∀ [Host]
    {kBool kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash : Nat}
    (_hBool : Placed NativeRustcX64.Wrapper.XmssBool.code kBool)
    (_hVerify : Placed Xmss.XmssVerify.code kVerify)
    (_hMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hMemset : Placed Common.Memset.code kMemset)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hUpdate : Placed Common.Update.code kUpdate)
    (_hFinalize : Placed Common.Finalize.code kFinalize)
    (_hHash : Placed Common.Hash.code kHash)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64)
    (_hStackOk : StackOk initState wrapperStackSize)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (_hPkBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState)
    (_hMsgBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList initState)
    (_hSigBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList initState)
    (_hGotSlots : GotAt initState wrapperStackSize [] ["xmss_verify", "memcpy", "memset"]),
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

/-- Invalid pointer/length rejection by x86-64 `xmss_verify_checked`, confined to only the 8-byte return address at `RSP`. -/
def WrapperCheckedInvalid : Prop :=
  ∀ [Host]
    {kChk : Nat} (_hChk : Placed NativeRustcX64.Wrapper.XmssChecked.code kChk)
    (initState : MachineData) (retAddr : Int64) (errCode : Nat)
    (_hsp8 : (rspOf initState).toNat + 8 ≤ 2 ^ 64)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hErr : checkedErrorCode (reg initState .rdi) (reg initState .rsi)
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
      ⟨confinedState, label NativeRustcX64.Wrapper.XmssChecked.entryLabel⟩

/-- Valid pointer/length execution of x86-64 `xmss_verify_checked`, composed with `verify_confined`. -/
def WrapperCheckedValidConfined : Prop :=
  ∀ [Host]
    {kChk kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash : Nat}
    (_hChk : Placed NativeRustcX64.Wrapper.XmssChecked.code kChk)
    (_hVerify : Placed Xmss.XmssVerify.code kVerify)
    (_hMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hMemset : Placed Common.Memset.code kMemset)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hUpdate : Placed Common.Update.code kUpdate)
    (_hFinalize : Placed Common.Finalize.code kFinalize)
    (_hHash : Placed Common.Hash.code kHash)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64) (leafWord : UInt64)
    (_hValid : checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = none)
    (_hStackOk : StackOk initState wrapperStackSize)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hLeafArg : BytesAt initState.dmem (rspOf initState + 8#64) (wordBytes leafWord))
    (_hLeafNoWrap : NoWrap (rspOf initState + 8#64) 8)
    (_hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (_hPkBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState)
    (_hMsgBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdx) msgBytes.toList initState)
    (_hSigBuf : WrapperReadOnlyBuf initState.dmem (reg initState .r8) sigBytes.toList initState)
    (_hGotSlots : GotAt initState wrapperStackSize [] ["xmss_verify", "memcpy", "memset"]),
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

/-- Full-memory correctness, write framing, ABI, `zmms`, and `df` preservation of x86-64 `xmss_verify_bool`. -/
def WrapperBoolCorrect : Prop :=
  ∀ [Host]
    {kBool kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash : Nat}
    (_hBool : Placed NativeRustcX64.Wrapper.XmssBool.code kBool)
    (_hVerify : Placed Xmss.XmssVerify.code kVerify)
    (_hMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hMemset : Placed Common.Memset.code kMemset)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hUpdate : Placed Common.Update.code kUpdate)
    (_hFinalize : Placed Common.Finalize.code kFinalize)
    (_hHash : Placed Common.Hash.code kHash)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64)
    (_hStackOk : StackOk initState wrapperStackSize)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (_hPkBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState)
    (_hMsgBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList initState)
    (_hSigBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList initState)
    (_hGotSlots : GotAt initState wrapperStackSize [] ["xmss_verify", "memcpy", "memset"]),
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf initState + 8#64 ∧
        reg finalState.data .rax = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ (leafIndexOf (reg initState .rcx)) ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottom initState wrapperStackSize) wrapperStackSize) ∧
        Saved initState finalState.data ∧
        finalState.data.zmms = initState.zmms ∧
        finalState.data.df = initState.df)
      ⟨initState, label NativeRustcX64.Wrapper.XmssBool.entryLabel⟩

/-- Full-memory invalid pointer/length rejection by x86-64 `xmss_verify_checked`. -/
def WrapperCheckedInvalidCorrect : Prop :=
  ∀ [Host]
    {kChk : Nat} (_hChk : Placed NativeRustcX64.Wrapper.XmssChecked.code kChk)
    (initState : MachineData) (retAddr : Int64) (errCode : Nat)
    (_hsp8 : (rspOf initState).toNat + 8 ≤ 2 ^ 64)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hErr : checkedErrorCode (reg initState .rdi) (reg initState .rsi)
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
      ⟨initState, label NativeRustcX64.Wrapper.XmssChecked.entryLabel⟩

/-- Full-memory valid pointer/length execution of x86-64 `xmss_verify_checked`. -/
def WrapperCheckedValidCorrect : Prop :=
  ∀ [Host]
    {kChk kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash : Nat}
    (_hChk : Placed NativeRustcX64.Wrapper.XmssChecked.code kChk)
    (_hVerify : Placed Xmss.XmssVerify.code kVerify)
    (_hMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hMemset : Placed Common.Memset.code kMemset)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hUpdate : Placed Common.Update.code kUpdate)
    (_hFinalize : Placed Common.Finalize.code kFinalize)
    (_hHash : Placed Common.Hash.code kHash)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64) (leafWord : UInt64)
    (_hValid : checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = none)
    (_hStackOk : StackOk initState wrapperStackSize)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hLeafArg : BytesAt initState.dmem (rspOf initState + 8#64) (wordBytes leafWord))
    (_hLeafNoWrap : NoWrap (rspOf initState + 8#64) 8)
    (_hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (_hPkBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState)
    (_hMsgBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdx) msgBytes.toList initState)
    (_hSigBuf : WrapperReadOnlyBuf initState.dmem (reg initState .r8) sigBytes.toList initState)
    (_hGotSlots : GotAt initState wrapperStackSize [] ["xmss_verify", "memcpy", "memset"]),
    Eventually (step1 Host.exe)
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf initState + 8#64 ∧
        reg finalState.data .rax = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ (leafIndexOf leafWord.toBitVec) ⟨msgBytes⟩ ⟨sigBytes⟩ then 0 else 1) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottom initState wrapperStackSize) wrapperStackSize) ∧
        Saved initState finalState.data ∧
        finalState.data.zmms = initState.zmms ∧
        finalState.data.df = initState.df)
      ⟨initState, label NativeRustcX64.Wrapper.XmssChecked.entryLabel⟩

/-- **The end theorems of the x86-64 leanXMSS machine-code verifier and bindings wrappers.** -/
structure Theorems : Prop where
  verifyCorrect : VerifyCorrect
  verifyConfined : VerifyConfined
  wrapperBoolConfined : WrapperBoolConfined
  wrapperBoolCorrect : WrapperBoolCorrect
  wrapperCheckedInvalid : WrapperCheckedInvalid
  wrapperCheckedInvalidCorrect : WrapperCheckedInvalidCorrect
  wrapperCheckedValidConfined : WrapperCheckedValidConfined
  wrapperCheckedValidCorrect : WrapperCheckedValidCorrect

end XmssAsm.Statement.X64

end
