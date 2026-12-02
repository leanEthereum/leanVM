module

public import Statement.LeanSphincs
public import SphincsAsm.Statement.Decode
public import Elf.Arm.Host
public import Elf.Arm.Basic
public import Elf.Arm.Data
public import Elf.Arm.Restrict
public import Elf.Arm.Spec.Mem
public import NativeRustcArm.Rodata.Names
public import NativeRustcArm.Code.Sphincs
public import NativeRustcArm.Code.Sphincs.SphincsVerify
public import NativeRustcArm.Code.Sphincs.SphincsVerify.Names
public import NativeRustcArm.Code.Common.Memcpy
public import NativeRustcArm.Code.Common.Memset
public import NativeRustcArm.Code.Common.KeccakF
public import NativeRustcArm.Code.Common.Update
public import NativeRustcArm.Code.Common.Finalize

/-!
# End-theorem statements for the AArch64 rustc-compiled leanSPHINCS verifier

Statement-only module defining `VerifyCorrect`, `VerifyConfined`, and `Theorems` for the
AArch64 `sphincs_verify` assembly over `NativeRustcArm.Host`. Imports no proof or `Sym`
modules. `SphincsAsm.Arm` proves `SphincsAsm.Arm.theorems_hold : Theorems` under Lean's
three standard axioms.
-/

@[expose] public section

namespace SphincsAsm.Statement.Arm

open NativeRustc NativeRustcArm LeanVM.Protocol.KeccakHash SphincsAsm.Statement

/-- Byte length of the three-entry `LAYER_HEIGHTS` table (`[8, 8, 10]` as 64-bit words). -/
abbrev layerHeightsSize : Nat := 24

/-- The 24 bytes of `LAYER_HEIGHTS` in `.rodata`. -/
abbrev layerHeightsBytes : List UInt8 := ([8, 8, 10] : List UInt64).flatMap wordBytes

/-- The 192 bytes of Keccak-f[1600] round constants in `.rodata`. -/
abbrev roundConstsBytes : List UInt8 := LeanVM.Parameters.keccakRC.flatMap wordBytes

/-- Byte length of the 24 Keccak-f[1600] round constants (192 bytes). -/
abbrev roundConstsSize : Nat := roundConstsBytes.length

/-- Total stack bytes below entry SP used by `sphincs_verify` and its callees (22,192 bytes). -/
abbrev sphincsStackSize : Nat := 22192

/-- Address of the Keccak round constants table in `.rodata`. -/
abbrev roundConstsAddr [Labels] : BitVec 64 := (label NativeRustcArm.roundConstantsLabel).toBitVec

/-- Address of the `LAYER_HEIGHTS` table in `.rodata`. -/
abbrev layerHeightsAddr [Labels] : BitVec 64 := (label NativeRustcArm.layerHeightsLabel).toBitVec

/-- Lowest address of the `stackSize`-byte stack frame below entry SP. -/
abbrev stackBottom (m : MachineData) (stackSize : Nat) : BitVec 64 :=
  m.regs.SP.toBitVec - BitVec.ofNat 64 stackSize

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the entry stack span. -/
def ReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) (stackSpan : Nat) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottom initState sphincsStackSize) stackSpan

/-- Functional correctness, write framing, and AAPCS64 ABI preservation of AArch64 `sphincs_verify`. -/
def VerifyCorrect : Prop :=
  ∀ [NativeRustcArm.Host]
    {kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize : Nat}
    (_hpVerify : Placed Sphincs.SphincsVerify.code kVerify)
    (_hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hpMemset : Placed Common.Memset.code kMemset)
    (_hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hpUpdate : Placed Common.Update.code kUpdate)
    (_hpFinalize : Placed Common.Finalize.code kFinalize)
    (pkBytes : Vector UInt8 pkSize)
    (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (_hStackOk : StackOk initState sphincsStackSize)
    (_hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes
      initState sphincsStackSize)
    (_hLayerHeights : ReadOnlyBuf initState.dmem layerHeightsAddr layerHeightsBytes
      initState sphincsStackSize)
    (_hPkBuf : ReadOnlyBuf initState.dmem initState.regs.X0.toBitVec pkBytes.toList
      initState sphincsStackSize)
    (_hMsgBuf : ReadOnlyBuf initState.dmem initState.regs.X1.toBitVec msgBytes.toList
      initState sphincsStackSize)
    (_hSigBuf : ReadOnlyBuf initState.dmem initState.regs.X2.toBitVec sigBytes.toList
      initState sphincsStackSize),
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = retOf initState ∧
        finalState.data.regs.X0 = (if _root_.Sphincs.verifyWithKeccak
          (Native.SphincsVerifier.decodePk pkBytes.toList)
          (Native.SphincsVerifier.decodeMsg msgBytes.toList)
          (Native.SphincsVerifier.decodeSig sigBytes.toList) then 1 else 0) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottom initState sphincsStackSize) sphincsStackSize) ∧
        Saved initState finalState.data)
      ⟨initState, label NativeRustcArm.Sphincs.SphincsVerify.entryLabel⟩

/-- Full correctness with every byte outside the declared stack, input, and `.rodata` regions unmapped. -/
def VerifyConfined : Prop :=
  ∀ [NativeRustcArm.Host]
    {kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize : Nat}
    (_hpVerify : Placed Sphincs.SphincsVerify.code kVerify)
    (_hpMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hpMemset : Placed Common.Memset.code kMemset)
    (_hpKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hpUpdate : Placed Common.Update.code kUpdate)
    (_hpFinalize : Placed Common.Finalize.code kFinalize)
    (pkBytes : Vector UInt8 pkSize)
    (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (_hStackOk : StackOk initState sphincsStackSize)
    (_hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes
      initState sphincsStackSize)
    (_hLayerHeights : ReadOnlyBuf initState.dmem layerHeightsAddr layerHeightsBytes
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
      (layerHeightsAddr, layerHeightsSize)]
    let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
    (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState ↦
        finalState.pc = retOf confinedState ∧
        finalState.data.regs.X0 = (if _root_.Sphincs.verifyWithKeccak
          (Native.SphincsVerifier.decodePk pkBytes.toList)
          (Native.SphincsVerifier.decodeMsg msgBytes.toList)
          (Native.SphincsVerifier.decodeSig sigBytes.toList) then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState sphincsStackSize) sphincsStackSize) ∧
        Saved confinedState finalState.data)
      ⟨confinedState, label NativeRustcArm.Sphincs.SphincsVerify.entryLabel⟩

/-- **The end theorems of the AArch64 leanSPHINCS machine-code verifier.** -/
structure Theorems : Prop where
  verifyCorrect : VerifyCorrect
  verifyConfined : VerifyConfined
  rcData : dataAt NativeRustcArm.roundConstantsLabel Sphincs.rodata = some roundConstsBytes
  lhData : dataAt NativeRustcArm.layerHeightsLabel Sphincs.rodata = some layerHeightsBytes
  decode : DecodeTheorems

end SphincsAsm.Statement.Arm

end
