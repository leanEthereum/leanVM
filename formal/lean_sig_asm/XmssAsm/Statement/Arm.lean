module

public import Statement.LeanXmss
public import XmssAsm.Statement.Sizes
public import Elf.Arm.Host
public import Elf.Arm.Basic
public import Elf.Arm.Data
public import Elf.Arm.Restrict
public import Elf.Arm.Spec.Mem
public import NativeRustcArm.Rodata.Names
public import NativeRustcArm.Code.Xmss
public import NativeRustcArm.Code.Xmss.XmssVerify
public import NativeRustcArm.Code.Xmss.XmssVerify.Names
public import NativeRustcArm.Code.Common.Program
public import NativeRustcArm.Code.Common.Memcpy
public import NativeRustcArm.Code.Common.Memset
public import NativeRustcArm.Code.Common.KeccakF
public import NativeRustcArm.Code.Common.Update
public import NativeRustcArm.Code.Common.Finalize
public import NativeRustcArm.Code.Common.Hash
public import NativeRustcArm.Wrapper.Code.XmssBool
public import NativeRustcArm.Wrapper.Code.XmssChecked

/-!
# End-theorem statements for the AArch64 rustc-compiled leanXMSS verifier

Statement-only module defining `VerifyCorrect`, `VerifyConfined`, the statements of the bindings
wrappers `xmss_verify_bool` and `xmss_verify_checked`, and `Theorems` for the AArch64 `xmss_verify`
assembly over `NativeRustcArm.Host`. Imports no proof or `Sym` modules.
`XmssAsm.Arm` proves `XmssAsm.Arm.theorems_hold : Theorems` under Lean's three standard axioms.
-/

@[expose] public section

namespace XmssAsm.Statement.Arm

open NativeRustc NativeRustcArm LeanVM.Protocol.KeccakHash XmssAsm.Statement

/-- The bytes rustc's assembly holds at the Keccak round-constants label, in the shared functions'
program. -/
abbrev roundConstsBytes : List UInt8 :=
  tableAt NativeRustcArm.roundConstantsLabel Common.rodata

/-- Byte length of the Keccak-f[1600] round constants table. -/
abbrev roundConstsSize : Nat := roundConstsBytes.length

/-- The label of the framed context `FRAME` (`0 | 18 | CONTEXT`, 20 bytes) in rustc's AArch64 data, whose first
16 bytes the digest's input copies from `.rodata`. -/
abbrev framedContextLabel : String := ".Lanon.c48eeebe51df58ee18da8956fd5a3c7c.0"

/-- The 20 bytes rustc's assembly holds at the framed context's label, in leanXMSS's program. -/
abbrev framedContextTable : List UInt8 :=
  tableAt framedContextLabel Xmss.rodata

/-- Byte length of the part of the framed context that the code reads. -/
abbrev framedContextSize : Nat := 16

/-- The first 16 bytes of the framed context (`0 | 18 | leanXMSS:h32w`): the digest's input copies them
from `.rodata`, and the code writes the last four bytes as an immediate. -/
abbrev framedContextBytes : List UInt8 :=
  framedContextTable.take framedContextSize

/-- Total stack bytes below entry SP used by `xmss_verify` and its callees. -/
abbrev xmssStackSize : Nat := 7200

/-- Address of the Keccak round constants table in `.rodata`. -/
abbrev roundConstsAddr [Labels] : BitVec 64 := (label NativeRustcArm.roundConstantsLabel).toBitVec

/-- Address of the framed context in `.rodata`. -/
abbrev framedContextAddr [Labels] : BitVec 64 := (label framedContextLabel).toBitVec

/-- Lowest address of the `stackSize`-byte stack frame below entry SP. -/
abbrev stackBottom (m : MachineData) (stackSize : Nat) : BitVec 64 :=
  m.regs.SP.toBitVec - BitVec.ofNat 64 stackSize

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the entry stack span. -/
def ReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) (stackSpan : Nat) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottom initState xmssStackSize) stackSpan

/-- The return address of `m` (X30) is outside the placed code of every function of `Fs`: wherever
the program holds one of them, none of its directives is at that address. The machine's program
counter is at a directive of these functions until they return, so a run from an entry that
reaches the return address has left them: it did not stop at the entry or at a later instruction
of the function (`NativeRustcArm.Spec`). A caller's return address lies in the caller's own code. -/
def RetOutside [NativeRustcArm.Host] (m : MachineData) (Fs : List (List Directive)) : Prop :=
  ∀ F ∈ Fs, ∀ k, Placed F k → ∀ j < F.length, retOf m ≠ NativeRustcArm.Host.addrOf (k + j)

/-- The code that a call of `xmss_verify` runs: its own and its six callees'. -/
abbrev verifyCodes : List (List Directive) :=
  [Xmss.XmssVerify.code, Common.Memcpy.code, Common.Memset.code, Common.KeccakF.code,
    Common.Update.code, Common.Finalize.code, Common.Hash.code]

/-- Functional correctness, write framing, and AAPCS64 ABI preservation of AArch64 `xmss_verify`. -/
def VerifyCorrect : Prop :=
  ∀ [NativeRustcArm.Host]
    {kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash : Nat}
    (_hpVerify : Placed Xmss.XmssVerify.code kVerify)
    (_hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hpMemset : Placed Common.Memset.code kMemset)
    (_hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hpUpdate : Placed Common.Update.code kUpdate)
    (_hpFinalize : Placed Common.Finalize.code kFinalize)
    (_hpHash : Placed Common.Hash.code kHash)
    (pkBytes : Vector UInt8 pkSize)
    (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (_hRet : RetOutside initState verifyCodes)
    (_hStackOk : StackOk initState xmssStackSize)
    (_hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes
      initState xmssStackSize)
    (_hFramedContext : ReadOnlyBuf initState.dmem framedContextAddr framedContextBytes
      initState xmssStackSize)
    (_hPkBuf : ReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList
      initState xmssStackSize)
    (_hMsgBuf : ReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList
      initState xmssStackSize)
    (_hSigBuf : ReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList
      initState xmssStackSize),
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = retOf initState ∧
        finalState.data.regs.X0 = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ (leafIndexOf initState.regs.X3.toBitVec) ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottom initState xmssStackSize) xmssStackSize) ∧
        Saved initState finalState.data)
      ⟨initState, label NativeRustcArm.Xmss.XmssVerify.entryLabel⟩

/-- Full correctness with every byte outside the declared stack, input, and `.rodata` regions unmapped. -/
def VerifyConfined : Prop :=
  ∀ [NativeRustcArm.Host]
    {kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash : Nat}
    (_hpVerify : Placed Xmss.XmssVerify.code kVerify)
    (_hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hpMemset : Placed Common.Memset.code kMemset)
    (_hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hpUpdate : Placed Common.Update.code kUpdate)
    (_hpFinalize : Placed Common.Finalize.code kFinalize)
    (_hpHash : Placed Common.Hash.code kHash)
    (pkBytes : Vector UInt8 pkSize)
    (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (_hRet : RetOutside initState verifyCodes)
    (_hStackOk : StackOk initState xmssStackSize)
    (_hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes
      initState xmssStackSize)
    (_hFramedContext : ReadOnlyBuf initState.dmem framedContextAddr framedContextBytes
      initState xmssStackSize)
    (_hPkBuf : ReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList
      initState xmssStackSize)
    (_hMsgBuf : ReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList
      initState xmssStackSize)
    (_hSigBuf : ReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList
      initState xmssStackSize),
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

/-- Total stack bytes below entry SP used by the AArch64 wrappers. -/
abbrev wrapperStackSize : Nat := 16 + xmssStackSize

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the wrapper's stack span below entry SP. -/
def WrapperReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottom initState wrapperStackSize) wrapperStackSize

/-- Confinement, correctness, and AAPCS64 ABI preservation of AArch64 `xmss_verify_bool`. -/
def WrapperBoolConfined : Prop :=
  ∀ [NativeRustcArm.Host]
    {kBool kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash : Nat}
    (_hpBool : Placed NativeRustcArm.Wrapper.XmssBool.code kBool)
    (_hpVerify : Placed Xmss.XmssVerify.code kVerify)
    (_hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hpMemset : Placed Common.Memset.code kMemset)
    (_hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hpUpdate : Placed Common.Update.code kUpdate)
    (_hpFinalize : Placed Common.Finalize.code kFinalize)
    (_hpHash : Placed Common.Hash.code kHash)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (_hRet : RetOutside initState (NativeRustcArm.Wrapper.XmssBool.code :: verifyCodes))
    (_hStackOk : StackOk initState wrapperStackSize)
    (_hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (_hFramedContext : WrapperReadOnlyBuf initState.dmem framedContextAddr framedContextBytes initState)
    (_hPkBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState)
    (_hMsgBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList initState)
    (_hSigBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList initState),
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

/-- Invalid pointer/length rejection by AArch64 `xmss_verify_checked`, confined to empty data memory. -/
def WrapperCheckedInvalid : Prop :=
  ∀ [NativeRustcArm.Host]
    {kChk : Nat} (_hpChk : Placed NativeRustcArm.Wrapper.XmssChecked.code kChk)
    (initState : MachineData)
    (_hRet : RetOutside initState [NativeRustcArm.Wrapper.XmssChecked.code])
    (errCode : Nat)
    (_hErr : checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = some errCode),
    let confinedState := { initState with dmem := restrictMemory initState.dmem [] }
    (∀ addr, confinedState.dmem.get? addr = none) ∧
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = retOf confinedState ∧
        finalState.data.regs.X0 = UInt64.ofNat errCode ∧
        finalState.data.dmem = confinedState.dmem ∧
        Saved confinedState finalState.data)
      ⟨confinedState, label NativeRustcArm.Wrapper.XmssChecked.entryLabel⟩

/-- Valid pointer/length execution of AArch64 `xmss_verify_checked`, composed with `verify_confined`. -/
def WrapperCheckedValidConfined : Prop :=
  ∀ [NativeRustcArm.Host]
    {kChk kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash : Nat}
    (_hpChk : Placed NativeRustcArm.Wrapper.XmssChecked.code kChk)
    (_hpVerify : Placed Xmss.XmssVerify.code kVerify)
    (_hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hpMemset : Placed Common.Memset.code kMemset)
    (_hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hpUpdate : Placed Common.Update.code kUpdate)
    (_hpFinalize : Placed Common.Finalize.code kFinalize)
    (_hpHash : Placed Common.Hash.code kHash)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (_hRet : RetOutside initState (NativeRustcArm.Wrapper.XmssChecked.code :: verifyCodes))
    (_hValid : checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = none)
    (_hStackOk : StackOk initState wrapperStackSize)
    (_hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (_hFramedContext : WrapperReadOnlyBuf initState.dmem framedContextAddr framedContextBytes initState)
    (_hPkBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState)
    (_hMsgBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X2.toBitVec msgBytes.toList initState)
    (_hSigBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X4.toBitVec sigBytes.toList initState),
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

/-- Full-memory correctness, write framing, and AAPCS64 ABI preservation of AArch64 `xmss_verify_bool`. -/
def WrapperBoolCorrect : Prop :=
  ∀ [NativeRustcArm.Host]
    {kBool kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash : Nat}
    (_hpBool : Placed NativeRustcArm.Wrapper.XmssBool.code kBool)
    (_hpVerify : Placed Xmss.XmssVerify.code kVerify)
    (_hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hpMemset : Placed Common.Memset.code kMemset)
    (_hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hpUpdate : Placed Common.Update.code kUpdate)
    (_hpFinalize : Placed Common.Finalize.code kFinalize)
    (_hpHash : Placed Common.Hash.code kHash)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (_hRet : RetOutside initState (NativeRustcArm.Wrapper.XmssBool.code :: verifyCodes))
    (_hStackOk : StackOk initState wrapperStackSize)
    (_hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (_hFramedContext : WrapperReadOnlyBuf initState.dmem framedContextAddr framedContextBytes initState)
    (_hPkBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState)
    (_hMsgBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList initState)
    (_hSigBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList initState),
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = retOf initState ∧
        finalState.data.regs.X0 = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ (leafIndexOf initState.regs.X3.toBitVec) ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottom initState wrapperStackSize) wrapperStackSize) ∧
        Saved initState finalState.data)
      ⟨initState, label NativeRustcArm.Wrapper.XmssBool.entryLabel⟩

/-- Full-memory invalid pointer/length rejection by AArch64 `xmss_verify_checked`. -/
def WrapperCheckedInvalidCorrect : Prop :=
  ∀ [NativeRustcArm.Host]
    {kChk : Nat} (_hpChk : Placed NativeRustcArm.Wrapper.XmssChecked.code kChk)
    (initState : MachineData)
    (_hRet : RetOutside initState [NativeRustcArm.Wrapper.XmssChecked.code])
    (errCode : Nat)
    (_hErr : checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = some errCode),
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = retOf initState ∧
        finalState.data.regs.X0 = UInt64.ofNat errCode ∧
        SameOutside initState.dmem finalState.data.dmem (fun _ => False) ∧
        Saved initState finalState.data)
      ⟨initState, label NativeRustcArm.Wrapper.XmssChecked.entryLabel⟩

/-- Full-memory valid pointer/length execution of AArch64 `xmss_verify_checked`. -/
def WrapperCheckedValidCorrect : Prop :=
  ∀ [NativeRustcArm.Host]
    {kChk kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash : Nat}
    (_hpChk : Placed NativeRustcArm.Wrapper.XmssChecked.code kChk)
    (_hpVerify : Placed Xmss.XmssVerify.code kVerify)
    (_hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hpMemset : Placed Common.Memset.code kMemset)
    (_hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hpUpdate : Placed Common.Update.code kUpdate)
    (_hpFinalize : Placed Common.Finalize.code kFinalize)
    (_hpHash : Placed Common.Hash.code kHash)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (_hRet : RetOutside initState (NativeRustcArm.Wrapper.XmssChecked.code :: verifyCodes))
    (_hValid : checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = none)
    (_hStackOk : StackOk initState wrapperStackSize)
    (_hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (_hFramedContext : WrapperReadOnlyBuf initState.dmem framedContextAddr framedContextBytes initState)
    (_hPkBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState)
    (_hMsgBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X2.toBitVec msgBytes.toList initState)
    (_hSigBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X4.toBitVec sigBytes.toList initState),
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = retOf initState ∧
        finalState.data.regs.X0 = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ (leafIndexOf initState.regs.X6.toBitVec) ⟨msgBytes⟩ ⟨sigBytes⟩ then 0 else 1) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottom initState wrapperStackSize) wrapperStackSize) ∧
        Saved initState finalState.data)
      ⟨initState, label NativeRustcArm.Wrapper.XmssChecked.entryLabel⟩

/-- **The end theorems of the AArch64 leanXMSS machine-code verifier and bindings wrappers.** -/
structure Theorems : Prop where
  verifyCorrect : VerifyCorrect
  verifyConfined : VerifyConfined
  wrapperBoolConfined : WrapperBoolConfined
  wrapperBoolCorrect : WrapperBoolCorrect
  wrapperCheckedInvalid : WrapperCheckedInvalid
  wrapperCheckedInvalidCorrect : WrapperCheckedInvalidCorrect
  wrapperCheckedValidConfined : WrapperCheckedValidConfined
  wrapperCheckedValidCorrect : WrapperCheckedValidCorrect

end XmssAsm.Statement.Arm

end
