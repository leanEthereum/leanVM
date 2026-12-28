module

public import Spec.Schemes.LeanXmss
public import Bridge.XmssAsm.Statement.Sizes
public import Bridge.Elf.Arm.Host
public import Bridge.Elf.Arm.Basic
public import Bridge.Elf.Arm.Returns
public import Bridge.Elf.Arm.Data
public import Bridge.Elf.ReadRegions
public import Bridge.Elf.Arm.Spec.Mem
public import Bridge.NativeRustcArm.Rodata.Names
public import Bridge.NativeRustcArm.Code.Xmss
public import Bridge.NativeRustcArm.Code.Xmss.XmssVerify
public import Bridge.NativeRustcArm.Code.Xmss.XmssVerify.Names
public import Bridge.NativeRustcArm.Code.Common.Program
public import Bridge.NativeRustcArm.Code.Common.Memcpy
public import Bridge.NativeRustcArm.Code.Common.Memset
public import Bridge.NativeRustcArm.Code.Common.KeccakF
public import Bridge.NativeRustcArm.Code.Common.Update
public import Bridge.NativeRustcArm.Code.Common.Finalize
public import Bridge.NativeRustcArm.Code.Common.Hash
public import Bridge.NativeRustcArm.Wrapper.Code.XmssBool
public import Bridge.NativeRustcArm.Wrapper.Code.XmssChecked

/-!
# End-theorem statements for the AArch64 rustc-compiled leanXMSS verifier

Statement-only module defining `VerifyCorrect`, `VerifyConfined`, the statements of the bindings
wrappers `xmss_verify_bool` and `xmss_verify_checked`, and `Theorems` for the AArch64 `xmss_verify`
assembly over `NativeRustcArm.Host`. Imports no proof or `Sym` modules.

The end theorem is `XmssAsm.Arm.theorems_hold : Theorems`, proved in
`Proofs/lean_sig_asm/XmssAsm/Arm.lean` under Lean's three standard axioms.

Each statement assumes that the return address, X30 at the entry, is outside the code the call
runs (`¬ Inside Fs (retOf initState)`, which a return address in the caller's own code meets), and
concludes `RunsUntilExit Fs post entryState` (`Bridge.Elf.Arm.Returns`): every execution from the
entry stays at directives of the functions `Fs` until its first state outside them, and that state
is at the return address and satisfies `post`. So the conclusion describes the state after the
return, and no state that the run passes before it. Without the premise the conclusion is false.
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
abbrev framedContextLabel : String := ".Lanon.810959939c50a2dc974efe8625271b19.0"

/-- The 20 bytes rustc's assembly holds at the framed context's label, in leanXMSS's program. -/
abbrev framedContextTable : List UInt8 :=
  tableAt framedContextLabel Xmss.rodata

/-- Byte length of the part of the framed context that the code reads. -/
abbrev framedContextSize : Nat := 16

/-- The first 16 bytes of the framed context (`0 | 18 | leanXMSS:160-v`): the digest's input copies them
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

/-- The code that a call of `xmss_verify` runs: its own and its six callees'. -/
abbrev verifyCodes : List (List Directive) :=
  [Xmss.XmssVerify.code, Common.Memcpy.code, Common.Memset.code, Common.KeccakF.code,
    Common.Update.code, Common.Finalize.code, Common.Hash.code]

/-- Functional correctness, write framing, and AAPCS64 ABI preservation of AArch64 `xmss_verify`: entered
with a return address outside `verifyCodes`, it stays in that code until it returns, with the
verdict in X0. -/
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
    (_hRet : ¬ Inside verifyCodes (retOf initState))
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
    RunsUntilExit verifyCodes
      (fun finalState ↦
        finalState.pc = retOf initState ∧
        finalState.data.regs.X0 = (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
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
    (_hRet : ¬ Inside verifyCodes (retOf initState))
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
    RunsUntilExit verifyCodes
      (fun finalState ↦
        finalState.pc = retOf confinedState ∧
        finalState.data.regs.X0 = (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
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
    (_hRet : ¬ Inside (NativeRustcArm.Wrapper.XmssBool.code :: verifyCodes) (retOf initState))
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
    RunsUntilExit (NativeRustcArm.Wrapper.XmssBool.code :: verifyCodes)
      (fun finalState ↦
        finalState.pc = retOf confinedState ∧
        finalState.data.regs.X0 = (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState wrapperStackSize) wrapperStackSize) ∧
        Saved confinedState finalState.data)
      ⟨confinedState, label NativeRustcArm.Wrapper.XmssBool.entryLabel⟩

/-- Invalid pointer/length rejection by AArch64 `xmss_verify_checked`, confined to empty data memory: the
run stays in the wrapper's own code until it returns the error code, and never enters `xmss_verify`. -/
def WrapperCheckedInvalid : Prop :=
  ∀ [NativeRustcArm.Host]
    {kChk : Nat} (_hpChk : Placed NativeRustcArm.Wrapper.XmssChecked.code kChk)
    (initState : MachineData)
    (_hRet : ¬ Inside [NativeRustcArm.Wrapper.XmssChecked.code] (retOf initState))
    (errCode : Nat)
    (_hErr : checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = some errCode),
    let confinedState := { initState with dmem := restrictMemory initState.dmem [] }
    (∀ addr, confinedState.dmem.get? addr = none) ∧
    RunsUntilExit [NativeRustcArm.Wrapper.XmssChecked.code]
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
    (_hRet : ¬ Inside (NativeRustcArm.Wrapper.XmssChecked.code :: verifyCodes) (retOf initState))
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
    RunsUntilExit (NativeRustcArm.Wrapper.XmssChecked.code :: verifyCodes)
      (fun finalState ↦
        finalState.pc = retOf confinedState ∧
        finalState.data.regs.X0 = (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 0 else 1) ∧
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
    (_hRet : ¬ Inside (NativeRustcArm.Wrapper.XmssBool.code :: verifyCodes) (retOf initState))
    (_hStackOk : StackOk initState wrapperStackSize)
    (_hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (_hFramedContext : WrapperReadOnlyBuf initState.dmem framedContextAddr framedContextBytes initState)
    (_hPkBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState)
    (_hMsgBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList initState)
    (_hSigBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList initState),
    RunsUntilExit (NativeRustcArm.Wrapper.XmssBool.code :: verifyCodes)
      (fun finalState ↦
        finalState.pc = retOf initState ∧
        finalState.data.regs.X0 = (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottom initState wrapperStackSize) wrapperStackSize) ∧
        Saved initState finalState.data)
      ⟨initState, label NativeRustcArm.Wrapper.XmssBool.entryLabel⟩

/-- Full-memory invalid pointer/length rejection by AArch64 `xmss_verify_checked`. -/
def WrapperCheckedInvalidCorrect : Prop :=
  ∀ [NativeRustcArm.Host]
    {kChk : Nat} (_hpChk : Placed NativeRustcArm.Wrapper.XmssChecked.code kChk)
    (initState : MachineData)
    (_hRet : ¬ Inside [NativeRustcArm.Wrapper.XmssChecked.code] (retOf initState))
    (errCode : Nat)
    (_hErr : checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = some errCode),
    RunsUntilExit [NativeRustcArm.Wrapper.XmssChecked.code]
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
    (_hRet : ¬ Inside (NativeRustcArm.Wrapper.XmssChecked.code :: verifyCodes) (retOf initState))
    (_hValid : checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = none)
    (_hStackOk : StackOk initState wrapperStackSize)
    (_hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (_hFramedContext : WrapperReadOnlyBuf initState.dmem framedContextAddr framedContextBytes initState)
    (_hPkBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState)
    (_hMsgBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X2.toBitVec msgBytes.toList initState)
    (_hSigBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X4.toBitVec sigBytes.toList initState),
    RunsUntilExit (NativeRustcArm.Wrapper.XmssChecked.code :: verifyCodes)
      (fun finalState ↦
        finalState.pc = retOf initState ∧
        finalState.data.regs.X0 = (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 0 else 1) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottom initState wrapperStackSize) wrapperStackSize) ∧
        Saved initState finalState.data)
      ⟨initState, label NativeRustcArm.Wrapper.XmssChecked.entryLabel⟩

/-- **The end theorems of the AArch64 leanXMSS machine-code verifier and bindings wrappers.** Each
says that the call returns: from the entry, with the return address outside the code it runs, every
execution stays in that code until it leaves it at the return address in the state described. -/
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
