module

public import Spec.Schemes.LeanSphincs
public import Bridge.SphincsAsm.Statement.Decode
public import Bridge.Native.Sphincs.Layout
public import Bridge.Elf.Arm.Host
public import Bridge.Elf.Arm.Basic
public import Bridge.Elf.Arm.Returns
public import Bridge.Elf.Arm.Data
public import Bridge.Elf.ReadRegions
public import Bridge.Elf.Arm.Spec.Mem
public import Bridge.NativeRustcArm.Rodata.Names
public import Bridge.NativeRustcArm.Code.Sphincs
public import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify
public import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Names
public import Bridge.NativeRustcArm.Code.Common.Program
public import Bridge.NativeRustcArm.Code.Common.Memcpy
public import Bridge.NativeRustcArm.Code.Common.Memset
public import Bridge.NativeRustcArm.Code.Common.KeccakF
public import Bridge.NativeRustcArm.Code.Common.Update
public import Bridge.NativeRustcArm.Code.Common.Finalize
public import Bridge.NativeRustcArm.Code.Common.Hash
public import Bridge.NativeRustcArm.Code.Sphincs.WotsLeaf
public import Bridge.NativeRustcArm.Code.Sphincs.TreeFold
public import Bridge.NativeRustcArm.Wrapper.Code.Bool
public import Bridge.NativeRustcArm.Wrapper.Code.Checked

/-!
# End-theorem statements for the AArch64 rustc-compiled leanSPHINCS verifier

The end theorem is `SphincsAsm.Arm.theorems_hold : Theorems`, proved in
`Proofs/lean_sig_asm/SphincsAsm/Arm.lean` under Lean's three standard axioms.

Statement-only module defining `VerifyCorrect`, `VerifyConfined`, and `Theorems` for the
AArch64 `sphincs_verify` assembly over `NativeRustcArm.Host`. Imports no proof or `Sym`
modules.

Each statement assumes that the return address, X30 at the entry, is outside the code the call
runs (`¬ Inside Fs (retOf initState)`, which a return address in the caller's own code meets), and
concludes `RunsUntilExit Fs post entryState` (`Bridge.Elf.Arm.Returns`): every execution from the
entry stays at directives of the functions `Fs` until its first state outside them, and that state
is at the return address and satisfies `post`. So the conclusion describes the state after the
return, and no state that the run passes before it. Without the premise the conclusion is false.
-/

@[expose] public section

namespace SphincsAsm.Statement.Arm

open NativeRustc NativeRustcArm LeanVM.Protocol.KeccakHash SphincsAsm.Statement

/-- The bytes rustc's assembly holds at the `FRAME` label, in leanSPHINCS's program. -/
abbrev frameBytes : List UInt8 :=
  tableAt NativeRustcArm.frameLabel Sphincs.rodata

/-- Byte length of the framed context. -/
abbrev frameSize : Nat := frameBytes.length

/-- The bytes rustc's assembly holds at the Keccak round-constants label, in the shared functions'
program. -/
abbrev roundConstsBytes : List UInt8 :=
  tableAt NativeRustcArm.roundConstantsLabel Common.rodata

/-- Byte length of the 24 Keccak-f[1600] round constants (192 bytes). -/
abbrev roundConstsSize : Nat := roundConstsBytes.length

/-- Total stack bytes below entry SP used by `sphincs_verify` and its callees. -/
abbrev sphincsStackSize : Nat := 19888

/-- Address of the Keccak round constants table in `.rodata`. -/
abbrev roundConstsAddr [Labels] : BitVec 64 := (label NativeRustcArm.roundConstantsLabel).toBitVec

/-- Address of the framed context in `.rodata`. -/
abbrev frameAddr [Labels] : BitVec 64 := (label NativeRustcArm.frameLabel).toBitVec

/-- Lowest address of the `stackSize`-byte stack frame below entry SP. -/
abbrev stackBottom (m : MachineData) (stackSize : Nat) : BitVec 64 :=
  m.regs.SP.toBitVec - BitVec.ofNat 64 stackSize

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the entry stack span. -/
def ReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) (stackSpan : Nat) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottom initState sphincsStackSize) stackSpan

/-- The code that a call of `sphincs_verify` runs: its own and its eight callees'. -/
abbrev verifyCodes : List (List Directive) :=
  [Sphincs.SphincsVerify.code, Common.Memcpy.code, Common.Memset.code, Common.KeccakF.code,
    Common.Update.code, Common.Finalize.code, Common.Hash.code, Sphincs.WotsLeaf.code,
    Sphincs.TreeFold.code]

/-- Functional correctness, write framing, and AAPCS64 ABI preservation of AArch64 `sphincs_verify`: entered
with a return address outside `verifyCodes`, it stays in that code until it returns, with the
verdict in X0. -/
def VerifyCorrect : Prop :=
  ∀ [NativeRustcArm.Host]
    {kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash kWots kTree : Nat}
    (_hpVerify : Placed Sphincs.SphincsVerify.code kVerify)
    (_hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hpMemset : Placed Common.Memset.code kMemset)
    (_hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hpUpdate : Placed Common.Update.code kUpdate)
    (_hpFinalize : Placed Common.Finalize.code kFinalize)
    (_hpHash : Placed Common.Hash.code kHash)
    (_hpWots : Placed Sphincs.WotsLeaf.code kWots)
    (_hpTree : Placed Sphincs.TreeFold.code kTree)
    (pkBytes : Vector UInt8 pkSize)
    (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (_hRet : ¬ Inside verifyCodes (retOf initState))
    (_hStackOk : StackOk initState sphincsStackSize)
    (_hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes
      initState sphincsStackSize)
    (_hFrame : ReadOnlyBuf initState.dmem frameAddr frameBytes
      initState sphincsStackSize)
    (_hPkBuf : ReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList
      initState sphincsStackSize)
    (_hMsgBuf : ReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList
      initState sphincsStackSize)
    (_hSigBuf : ReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList
      initState sphincsStackSize),
    RunsUntilExit verifyCodes
      (fun finalState ↦
        finalState.pc = retOf initState ∧
        finalState.data.regs.X0 = (if _root_.Sphincs.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottom initState sphincsStackSize) sphincsStackSize) ∧
        Saved initState finalState.data)
      ⟨initState, label NativeRustcArm.Sphincs.SphincsVerify.entryLabel⟩

/-- Full correctness with every byte outside the declared stack, input, and `.rodata` regions unmapped. -/
def VerifyConfined : Prop :=
  ∀ [NativeRustcArm.Host]
    {kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash kWots kTree : Nat}
    (_hpVerify : Placed Sphincs.SphincsVerify.code kVerify)
    (_hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hpMemset : Placed Common.Memset.code kMemset)
    (_hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hpUpdate : Placed Common.Update.code kUpdate)
    (_hpFinalize : Placed Common.Finalize.code kFinalize)
    (_hpHash : Placed Common.Hash.code kHash)
    (_hpWots : Placed Sphincs.WotsLeaf.code kWots)
    (_hpTree : Placed Sphincs.TreeFold.code kTree)
    (pkBytes : Vector UInt8 pkSize)
    (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (_hRet : ¬ Inside verifyCodes (retOf initState))
    (_hStackOk : StackOk initState sphincsStackSize)
    (_hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes
      initState sphincsStackSize)
    (_hFrame : ReadOnlyBuf initState.dmem frameAddr frameBytes
      initState sphincsStackSize)
    (_hPkBuf : ReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList
      initState sphincsStackSize)
    (_hMsgBuf : ReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList
      initState sphincsStackSize)
    (_hSigBuf : ReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList
      initState sphincsStackSize),
    let allowedRegions := [
      (stackBottom initState sphincsStackSize, sphincsStackSize),
      (initState.regs.X0.toBitVec, pkSize), (initState.regs.X1.toBitVec, msgSize),
      (initState.regs.X2.toBitVec, sigSize),
      (roundConstsAddr, roundConstsSize),
      (frameAddr, frameSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    RunsUntilExit verifyCodes
      (fun finalState ↦
        finalState.pc = retOf confinedState ∧
        finalState.data.regs.X0 = (if _root_.Sphincs.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState sphincsStackSize) sphincsStackSize) ∧
        Saved confinedState finalState.data)
      ⟨confinedState, label NativeRustcArm.Sphincs.SphincsVerify.entryLabel⟩

/-- Total stack bytes below entry SP used by the AArch64 wrappers (`16 + sphincsStackSize`). -/
abbrev wrapperStackSize : Nat := 16 + sphincsStackSize

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the wrapper's stack span below entry SP. -/
def WrapperReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottom initState wrapperStackSize) wrapperStackSize

/-- Confinement, correctness, and AAPCS64 ABI preservation of AArch64 `sphincs_verify_bool`. -/
def WrapperBoolConfined : Prop :=
  ∀ [NativeRustcArm.Host]
    {kBool kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash kWots kTree : Nat}
    (_hpBool : Placed NativeRustcArm.Wrapper.Bool.code kBool)
    (_hpVerify : Placed Sphincs.SphincsVerify.code kVerify)
    (_hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hpMemset : Placed Common.Memset.code kMemset)
    (_hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hpUpdate : Placed Common.Update.code kUpdate)
    (_hpFinalize : Placed Common.Finalize.code kFinalize)
    (_hpHash : Placed Common.Hash.code kHash)
    (_hpWots : Placed Sphincs.WotsLeaf.code kWots)
    (_hpTree : Placed Sphincs.TreeFold.code kTree)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (_hRet : ¬ Inside (NativeRustcArm.Wrapper.Bool.code :: verifyCodes) (retOf initState))
    (_hStackOk : StackOk initState wrapperStackSize)
    (_hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (_hFrame : WrapperReadOnlyBuf initState.dmem frameAddr frameBytes initState)
    (_hPkBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState)
    (_hMsgBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList initState)
    (_hSigBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList initState),
    let allowedRegions := [
      (stackBottom initState wrapperStackSize, wrapperStackSize),
      (initState.regs.X0.toBitVec, pkSize), (initState.regs.X1.toBitVec, msgSize),
      (initState.regs.X2.toBitVec, sigSize),
      (roundConstsAddr, roundConstsSize), (frameAddr, frameSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    RunsUntilExit (NativeRustcArm.Wrapper.Bool.code :: verifyCodes)
      (fun finalState ↦
        finalState.pc = retOf confinedState ∧
        finalState.data.regs.X0 = (if _root_.Sphincs.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState wrapperStackSize) wrapperStackSize) ∧
        Saved confinedState finalState.data)
      ⟨confinedState, label NativeRustcArm.Wrapper.Bool.entryLabel⟩

/-- Invalid pointer/length rejection by AArch64 `sphincs_verify_checked`, confined to empty data memory: the
run stays in the wrapper's own code until it returns the error code, and never enters `sphincs_verify`. -/
def WrapperCheckedInvalid : Prop :=
  ∀ [NativeRustcArm.Host]
    {kChk : Nat} (_hpChk : Placed NativeRustcArm.Wrapper.Checked.code kChk)
    (initState : MachineData)
    (_hRet : ¬ Inside [NativeRustcArm.Wrapper.Checked.code] (retOf initState))
    (errCode : Nat)
    (_hErr : Native.SphincsVerifier.checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = some errCode),
    let confinedState := { initState with dmem := restrictMemory initState.dmem [] }
    (∀ addr, confinedState.dmem.get? addr = none) ∧
    RunsUntilExit [NativeRustcArm.Wrapper.Checked.code]
      (fun finalState ↦
        finalState.pc = retOf confinedState ∧
        finalState.data.regs.X0 = UInt64.ofNat errCode ∧
        finalState.data.dmem = confinedState.dmem ∧
        Saved confinedState finalState.data)
      ⟨confinedState, label NativeRustcArm.Wrapper.Checked.entryLabel⟩

/-- Valid pointer/length execution of AArch64 `sphincs_verify_checked`, composed with `VerifyConfined`. -/
def WrapperCheckedValidConfined : Prop :=
  ∀ [NativeRustcArm.Host]
    {kChk kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash kWots kTree : Nat}
    (_hpChk : Placed NativeRustcArm.Wrapper.Checked.code kChk)
    (_hpVerify : Placed Sphincs.SphincsVerify.code kVerify)
    (_hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hpMemset : Placed Common.Memset.code kMemset)
    (_hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hpUpdate : Placed Common.Update.code kUpdate)
    (_hpFinalize : Placed Common.Finalize.code kFinalize)
    (_hpHash : Placed Common.Hash.code kHash)
    (_hpWots : Placed Sphincs.WotsLeaf.code kWots)
    (_hpTree : Placed Sphincs.TreeFold.code kTree)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (_hRet : ¬ Inside (NativeRustcArm.Wrapper.Checked.code :: verifyCodes) (retOf initState))
    (_hValid : Native.SphincsVerifier.checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = none)
    (_hStackOk : StackOk initState wrapperStackSize)
    (_hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (_hFrame : WrapperReadOnlyBuf initState.dmem frameAddr frameBytes initState)
    (_hPkBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState)
    (_hMsgBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X2.toBitVec msgBytes.toList initState)
    (_hSigBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X4.toBitVec sigBytes.toList initState),
    let allowedRegions := [
      (stackBottom initState wrapperStackSize, wrapperStackSize),
      (initState.regs.X0.toBitVec, pkSize), (initState.regs.X2.toBitVec, msgSize),
      (initState.regs.X4.toBitVec, sigSize),
      (roundConstsAddr, roundConstsSize), (frameAddr, frameSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    RunsUntilExit (NativeRustcArm.Wrapper.Checked.code :: verifyCodes)
      (fun finalState ↦
        finalState.pc = retOf confinedState ∧
        finalState.data.regs.X0 = (if _root_.Sphincs.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 0 else 1) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState wrapperStackSize) wrapperStackSize) ∧
        Saved confinedState finalState.data)
      ⟨confinedState, label NativeRustcArm.Wrapper.Checked.entryLabel⟩

/-- Full-memory correctness, write framing, and AAPCS64 ABI preservation of AArch64 `sphincs_verify_bool`. -/
def WrapperBoolCorrect : Prop :=
  ∀ [NativeRustcArm.Host]
    {kBool kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash kWots kTree : Nat}
    (_hpBool : Placed NativeRustcArm.Wrapper.Bool.code kBool)
    (_hpVerify : Placed Sphincs.SphincsVerify.code kVerify)
    (_hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hpMemset : Placed Common.Memset.code kMemset)
    (_hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hpUpdate : Placed Common.Update.code kUpdate)
    (_hpFinalize : Placed Common.Finalize.code kFinalize)
    (_hpHash : Placed Common.Hash.code kHash)
    (_hpWots : Placed Sphincs.WotsLeaf.code kWots)
    (_hpTree : Placed Sphincs.TreeFold.code kTree)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (_hRet : ¬ Inside (NativeRustcArm.Wrapper.Bool.code :: verifyCodes) (retOf initState))
    (_hStackOk : StackOk initState wrapperStackSize)
    (_hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (_hFrame : WrapperReadOnlyBuf initState.dmem frameAddr frameBytes initState)
    (_hPkBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState)
    (_hMsgBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList initState)
    (_hSigBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList initState),
    RunsUntilExit (NativeRustcArm.Wrapper.Bool.code :: verifyCodes)
      (fun finalState ↦
        finalState.pc = retOf initState ∧
        finalState.data.regs.X0 = (if _root_.Sphincs.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottom initState wrapperStackSize) wrapperStackSize) ∧
        Saved initState finalState.data)
      ⟨initState, label NativeRustcArm.Wrapper.Bool.entryLabel⟩

/-- Full-memory invalid pointer/length rejection by AArch64 `sphincs_verify_checked`. -/
def WrapperCheckedInvalidCorrect : Prop :=
  ∀ [NativeRustcArm.Host]
    {kChk : Nat} (_hpChk : Placed NativeRustcArm.Wrapper.Checked.code kChk)
    (initState : MachineData)
    (_hRet : ¬ Inside [NativeRustcArm.Wrapper.Checked.code] (retOf initState))
    (errCode : Nat)
    (_hErr : Native.SphincsVerifier.checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = some errCode),
    RunsUntilExit [NativeRustcArm.Wrapper.Checked.code]
      (fun finalState ↦
        finalState.pc = retOf initState ∧
        finalState.data.regs.X0 = UInt64.ofNat errCode ∧
        SameOutside initState.dmem finalState.data.dmem (fun _ => False) ∧
        Saved initState finalState.data)
      ⟨initState, label NativeRustcArm.Wrapper.Checked.entryLabel⟩

/-- Full-memory valid pointer/length execution of AArch64 `sphincs_verify_checked`. -/
def WrapperCheckedValidCorrect : Prop :=
  ∀ [NativeRustcArm.Host]
    {kChk kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash kWots kTree : Nat}
    (_hpChk : Placed NativeRustcArm.Wrapper.Checked.code kChk)
    (_hpVerify : Placed Sphincs.SphincsVerify.code kVerify)
    (_hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hpMemset : Placed Common.Memset.code kMemset)
    (_hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hpUpdate : Placed Common.Update.code kUpdate)
    (_hpFinalize : Placed Common.Finalize.code kFinalize)
    (_hpHash : Placed Common.Hash.code kHash)
    (_hpWots : Placed Sphincs.WotsLeaf.code kWots)
    (_hpTree : Placed Sphincs.TreeFold.code kTree)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (_hRet : ¬ Inside (NativeRustcArm.Wrapper.Checked.code :: verifyCodes) (retOf initState))
    (_hValid : Native.SphincsVerifier.checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = none)
    (_hStackOk : StackOk initState wrapperStackSize)
    (_hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (_hFrame : WrapperReadOnlyBuf initState.dmem frameAddr frameBytes initState)
    (_hPkBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList initState)
    (_hMsgBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X2.toBitVec msgBytes.toList initState)
    (_hSigBuf : WrapperReadOnlyBuf initState.dmem initState.regs.X4.toBitVec sigBytes.toList initState),
    RunsUntilExit (NativeRustcArm.Wrapper.Checked.code :: verifyCodes)
      (fun finalState ↦
        finalState.pc = retOf initState ∧
        finalState.data.regs.X0 = (if _root_.Sphincs.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 0 else 1) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottom initState wrapperStackSize) wrapperStackSize) ∧
        Saved initState finalState.data)
      ⟨initState, label NativeRustcArm.Wrapper.Checked.entryLabel⟩

/-- **The end theorems of the AArch64 leanSPHINCS machine-code verifier and bindings wrappers.** Each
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

end SphincsAsm.Statement.Arm

end
