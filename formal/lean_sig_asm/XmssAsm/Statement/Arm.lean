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

/-!
# End-theorem statements for the AArch64 rustc-compiled leanXMSS verifier

Statement-only module defining `VerifyCorrect`, `VerifyConfined`, and `Theorems` for the
AArch64 `xmss_verify` assembly over `NativeRustcArm.Host`. Imports no proof or `Sym` modules.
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

/-- The label of the framed context `FRAME` (`0 | 26 | CONTEXT`, 28 bytes) in rustc's AArch64 data, which the
digest's input copies from `.rodata`. -/
abbrev framedContextLabel : String := ".Lanon.c48eeebe51df58ee18da8956fd5a3c7c.0"

/-- The bytes rustc's assembly holds at the framed context's label, in leanXMSS's program: the
digest's input copies them. -/
abbrev framedContextBytes : List UInt8 :=
  tableAt framedContextLabel Xmss.rodata

/-- Byte length of the framed context (`0 || 26 || CONTEXT`, 28 bytes). -/
abbrev framedContextSize : Nat := 28

/-- Total stack bytes below entry SP used by `xmss_verify` and its callees (5,776 bytes). -/
abbrev xmssStackSize : Nat := 5776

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
    (_hRet : retOf initState ≠ label NativeRustcArm.Xmss.XmssVerify.entryLabel)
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
        finalState.data.regs.X0 = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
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
    (_hRet : retOf initState ≠ label NativeRustcArm.Xmss.XmssVerify.entryLabel)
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
        finalState.data.regs.X0 = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState xmssStackSize) xmssStackSize) ∧
        Saved confinedState finalState.data)
      ⟨confinedState, label NativeRustcArm.Xmss.XmssVerify.entryLabel⟩

/-- **The end theorems of the AArch64 leanXMSS machine-code verifier.** -/
structure Theorems : Prop where
  verifyCorrect : VerifyCorrect
  verifyConfined : VerifyConfined

end XmssAsm.Statement.Arm

end
