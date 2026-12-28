module

public import Spec.Schemes.LeanSphincs
public import Bridge.SphincsAsm.Statement.Decode
public import Bridge.Native.Sphincs.Layout
public import Bridge.Elf.X64.Basic
public import Bridge.Elf.X64.Returns
public import Bridge.Elf.X64.Data
public import Bridge.Elf.ReadRegions
public import Bridge.Elf.X64.Spec.Got
public import Bridge.NativeRustcX64.Rodata.Names
public import Bridge.NativeRustcX64.Code.Sphincs
public import Bridge.NativeRustcX64.Code.Sphincs.SphincsVerify
public import Bridge.NativeRustcX64.Code.Sphincs.SphincsVerify.Names
public import Bridge.NativeRustcX64.Code.Common.Program
public import Bridge.NativeRustcX64.Code.Common.Memcpy
public import Bridge.NativeRustcX64.Code.Common.Memset
public import Bridge.NativeRustcX64.Code.Common.KeccakF
public import Bridge.NativeRustcX64.Code.Common.Update
public import Bridge.NativeRustcX64.Code.Common.Finalize
public import Bridge.NativeRustcX64.Code.Common.Hash
public import Bridge.NativeRustcX64.Code.Sphincs.WotsLeaf
public import Bridge.NativeRustcX64.Code.Sphincs.TreeFold
public import Bridge.NativeRustcX64.Wrapper.Code.Bool
public import Bridge.NativeRustcX64.Wrapper.Code.Checked

/-!
# End-theorem statements for the x86-64 rustc-compiled leanSPHINCS verifier

The end theorem is `SphincsAsm.X64.theorems_hold : Theorems`, proved in
`Proofs/lean_sig_asm/SphincsAsm/X64.lean` under Lean's three standard axioms.

Statement-only module defining `VerifyCorrect`, `VerifyConfined`, and `Theorems` for the
x86-64 `sphincs_verify` assembly over Kraken's `Host`. Imports no proof or `Sym`
modules.

No statement assumes the direction flag clear at entry: the pinned assembly has no string
instruction, so no step reads it, and every statement concludes that it is kept.

Each statement takes how the call ends as a parameter (`CallEnd`, `Bridge.Elf.X64.Returns`), and
has two instances. The one named as the statement (`VerifyCorrect`) says that every execution
reaches the final state at the return address (`Reaches`): it says nothing of the states before
it. The one named with `Returns` (`VerifyCorrectReturns`) assumes that the return address, the 8
bytes at RSP at the entry, is outside the code the call runs (`¬ Inside Fs retAddr`, which a return
address in the caller's own code meets), and says that every execution stays in that code until
its first state outside it, which is the final state: the call returned (`ReturnsFrom Fs`).
-/

@[expose] public section

namespace SphincsAsm.Statement.X64

open NativeRustc NativeRustcX64 LeanVM.Protocol.KeccakHash SphincsAsm.Statement

/-- The bytes rustc's assembly holds at the Keccak round-constants label, in the shared functions'
program. -/
abbrev roundConstsBytes : List UInt8 :=
  tableAt NativeRustcX64.roundConstantsLabel Common.rodata

/-- Byte length of the 24 Keccak-f[1600] round constants (192 bytes). -/
abbrev roundConstsSize : Nat := roundConstsBytes.length

/-- Byte length of the x86-64 return address pushed at entry RSP. -/
abbrev retAddrSize : Nat := 8

/-- Byte length of a single 64-bit GOT slot. -/
abbrev gotSlotSize : Nat := 8

/-- Total stack bytes below entry RSP used by `sphincs_verify` and its callees. -/
abbrev sphincsStackSize : Nat := 20032

/-- Address of the Keccak round constants table in `.rodata`. -/
abbrev roundConstsAddr [Labels] : BitVec 64 := (label NativeRustcX64.roundConstantsLabel).toBitVec

/-- Lowest address of the `stackSize`-byte stack frame below entry RSP. -/
abbrev stackBottom (m : MachineData) (stackSize : Nat) : BitVec 64 :=
  rspOf m - BitVec.ofNat 64 stackSize

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the entry stack span. -/
def ReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) (stackSpan : Nat) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottom initState sphincsStackSize) stackSpan

/-- The functions a call of `sphincs_verify` runs: `sphincs_verify` and its callees. -/
abbrev verifyCodes : List (List Directive) :=
  [Sphincs.SphincsVerify.code, Common.Memcpy.code, Common.Memset.code, Common.KeccakF.code,
    Common.Update.code, Common.Finalize.code, Common.Hash.code, Sphincs.WotsLeaf.code,
    Sphincs.TreeFold.code]

/-- Functional correctness, write framing, and System V ABI preservation of x86-64 `sphincs_verify`.
`ends` says how the call ends at the return address. -/
def VerifyCorrectBy (ends : CallEnd) : Prop :=
  ∀ [Host]
    {kVerify : Nat} (_hVerify : Placed Sphincs.SphincsVerify.code kVerify)
    {kMemcpy : Nat} (_hMemcpy : Placed Common.Memcpy.code kMemcpy)
    {kMemset : Nat} (_hMemset : Placed Common.Memset.code kMemset)
    {kKeccakF : Nat} (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    {kUpdate : Nat} (_hUpdate : Placed Common.Update.code kUpdate)
    {kFinalize : Nat} (_hFinalize : Placed Common.Finalize.code kFinalize)
    {kHash : Nat} (_hHash : Placed Common.Hash.code kHash)
    {kWots : Nat} (_hWots : Placed Sphincs.WotsLeaf.code kWots)
    {kTree : Nat} (_hTree : Placed Sphincs.TreeFold.code kTree)
    (pkBytes : Vector UInt8 pkSize)
    (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (retAddr : Int64)
    (_hStackOk : StackOk initState sphincsStackSize)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes
      initState (sphincsStackSize + retAddrSize))
    (_hPkBuf : ReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList
      initState (sphincsStackSize + retAddrSize))
    (_hMsgBuf : ReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList
      initState (sphincsStackSize + retAddrSize))
    (_hSigBuf : ReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList
      initState (sphincsStackSize + retAddrSize))
    (_hGotSlots : GotAt initState sphincsStackSize [] ["memcpy", "memset"]),
    ends retAddr
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf initState + 8#64 ∧
        reg finalState.data .rax = (if _root_.Sphincs.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottom initState sphincsStackSize) sphincsStackSize) ∧
        Saved initState finalState.data ∧
        finalState.data.zmms = initState.zmms ∧
        finalState.data.df = initState.df)
      ⟨initState, label NativeRustcX64.Sphincs.SphincsVerify.entryLabel⟩

/-- `VerifyCorrectBy` of a run that reaches the return address (`Reaches`). -/
def VerifyCorrect : Prop := VerifyCorrectBy Reaches

/-- `VerifyCorrectBy` of a call that returns (`ReturnsFrom`): with the return address outside
`verifyCodes`, the run stays in that code until it leaves it there. -/
def VerifyCorrectReturns : Prop :=
  VerifyCorrectBy (ReturnsFrom verifyCodes)

/-- Full correctness with every byte outside the declared stack, input, `.rodata`, and GOT regions unmapped.
`ends` says how the call ends at the return address. -/
def VerifyConfinedBy (ends : CallEnd) : Prop :=
  ∀ [Host]
    {kVerify : Nat} (_hVerify : Placed Sphincs.SphincsVerify.code kVerify)
    {kMemcpy : Nat} (_hMemcpy : Placed Common.Memcpy.code kMemcpy)
    {kMemset : Nat} (_hMemset : Placed Common.Memset.code kMemset)
    {kKeccakF : Nat} (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    {kUpdate : Nat} (_hUpdate : Placed Common.Update.code kUpdate)
    {kFinalize : Nat} (_hFinalize : Placed Common.Finalize.code kFinalize)
    {kHash : Nat} (_hHash : Placed Common.Hash.code kHash)
    {kWots : Nat} (_hWots : Placed Sphincs.WotsLeaf.code kWots)
    {kTree : Nat} (_hTree : Placed Sphincs.TreeFold.code kTree)
    (pkBytes : Vector UInt8 pkSize)
    (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData)
    (retAddr : Int64)
    (_hStackOk : StackOk initState sphincsStackSize)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hRoundConsts : ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes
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

/-- `VerifyConfinedBy` of a run that reaches the return address (`Reaches`). -/
def VerifyConfined : Prop := VerifyConfinedBy Reaches

/-- `VerifyConfinedBy` of a call that returns (`ReturnsFrom`): with the return address outside
`verifyCodes`, the run stays in that code until it leaves it there. -/
def VerifyConfinedReturns : Prop :=
  VerifyConfinedBy (ReturnsFrom verifyCodes)

/-- Total stack bytes below entry RSP used by the x86-64 wrappers (`16 + sphincsStackSize`). -/
abbrev wrapperStackSize : Nat := 16 + sphincsStackSize

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the wrapper's entry stack span. -/
def WrapperReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottom initState wrapperStackSize) (wrapperStackSize + retAddrSize)

/-- Confinement, correctness, ABI, `zmms`, and `df` preservation of x86-64 `sphincs_verify_bool`.
`ends` says how the call ends at the return address. -/
def WrapperBoolConfinedBy (ends : CallEnd) : Prop :=
  ∀ [Host]
    {kBool kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash kWots kTree : Nat}
    (_hBool : Placed NativeRustcX64.Wrapper.Bool.code kBool)
    (_hVerify : Placed Sphincs.SphincsVerify.code kVerify)
    (_hMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hMemset : Placed Common.Memset.code kMemset)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hUpdate : Placed Common.Update.code kUpdate)
    (_hFinalize : Placed Common.Finalize.code kFinalize)
    (_hHash : Placed Common.Hash.code kHash)
    (_hWots : Placed Sphincs.WotsLeaf.code kWots)
    (_hTree : Placed Sphincs.TreeFold.code kTree)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64)
    (_hStackOk : StackOk initState wrapperStackSize)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (_hPkBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState)
    (_hMsgBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList initState)
    (_hSigBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList initState)
    (_hGotSlots : GotAt initState wrapperStackSize [] ["sphincs_verify", "memcpy", "memset"]),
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

/-- `WrapperBoolConfinedBy` of a run that reaches the return address (`Reaches`). -/
def WrapperBoolConfined : Prop := WrapperBoolConfinedBy Reaches

/-- `WrapperBoolConfinedBy` of a call that returns (`ReturnsFrom`): with the return address outside
the wrapper and `verifyCodes`, the run stays in that code until it leaves it there. -/
def WrapperBoolConfinedReturns : Prop :=
  WrapperBoolConfinedBy (ReturnsFrom (NativeRustcX64.Wrapper.Bool.code :: verifyCodes))

/-- Invalid pointer/length rejection by x86-64 `sphincs_verify_checked`, confined to only the 8-byte return address at `RSP`.
`ends` says how the call ends at the return address. -/
def WrapperCheckedInvalidBy (ends : CallEnd) : Prop :=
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

/-- `WrapperCheckedInvalidBy` of a run that reaches the return address (`Reaches`). -/
def WrapperCheckedInvalid : Prop := WrapperCheckedInvalidBy Reaches

/-- `WrapperCheckedInvalidBy` of a call that returns (`ReturnsFrom`): with the return address outside
the wrapper, the run stays in that code until it leaves it there. -/
def WrapperCheckedInvalidReturns : Prop :=
  WrapperCheckedInvalidBy (ReturnsFrom [NativeRustcX64.Wrapper.Checked.code])

/-- Valid pointer/length execution of x86-64 `sphincs_verify_checked`, composed with `VerifyConfined`.
`ends` says how the call ends at the return address. -/
def WrapperCheckedValidConfinedBy (ends : CallEnd) : Prop :=
  ∀ [Host]
    {kChk kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash kWots kTree : Nat}
    (_hChk : Placed NativeRustcX64.Wrapper.Checked.code kChk)
    (_hVerify : Placed Sphincs.SphincsVerify.code kVerify)
    (_hMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hMemset : Placed Common.Memset.code kMemset)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hUpdate : Placed Common.Update.code kUpdate)
    (_hFinalize : Placed Common.Finalize.code kFinalize)
    (_hHash : Placed Common.Hash.code kHash)
    (_hWots : Placed Sphincs.WotsLeaf.code kWots)
    (_hTree : Placed Sphincs.TreeFold.code kTree)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64)
    (_hValid : Native.SphincsVerifier.checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = none)
    (_hStackOk : StackOk initState wrapperStackSize)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (_hPkBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState)
    (_hMsgBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdx) msgBytes.toList initState)
    (_hSigBuf : WrapperReadOnlyBuf initState.dmem (reg initState .r8) sigBytes.toList initState)
    (_hGotSlots : GotAt initState wrapperStackSize [] ["sphincs_verify", "memcpy", "memset"]),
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

/-- `WrapperCheckedValidConfinedBy` of a run that reaches the return address (`Reaches`). -/
def WrapperCheckedValidConfined : Prop := WrapperCheckedValidConfinedBy Reaches

/-- `WrapperCheckedValidConfinedBy` of a call that returns (`ReturnsFrom`): with the return address outside
the wrapper and `verifyCodes`, the run stays in that code until it leaves it there. -/
def WrapperCheckedValidConfinedReturns : Prop :=
  WrapperCheckedValidConfinedBy (ReturnsFrom (NativeRustcX64.Wrapper.Checked.code :: verifyCodes))

/-- Full-memory correctness, write framing, ABI, `zmms`, and `df` preservation of x86-64 `sphincs_verify_bool`.
`ends` says how the call ends at the return address. -/
def WrapperBoolCorrectBy (ends : CallEnd) : Prop :=
  ∀ [Host]
    {kBool kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash kWots kTree : Nat}
    (_hBool : Placed NativeRustcX64.Wrapper.Bool.code kBool)
    (_hVerify : Placed Sphincs.SphincsVerify.code kVerify)
    (_hMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hMemset : Placed Common.Memset.code kMemset)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hUpdate : Placed Common.Update.code kUpdate)
    (_hFinalize : Placed Common.Finalize.code kFinalize)
    (_hHash : Placed Common.Hash.code kHash)
    (_hWots : Placed Sphincs.WotsLeaf.code kWots)
    (_hTree : Placed Sphincs.TreeFold.code kTree)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64)
    (_hStackOk : StackOk initState wrapperStackSize)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (_hPkBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState)
    (_hMsgBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList initState)
    (_hSigBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList initState)
    (_hGotSlots : GotAt initState wrapperStackSize [] ["sphincs_verify", "memcpy", "memset"]),
    ends retAddr
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf initState + 8#64 ∧
        reg finalState.data .rax = (if _root_.Sphincs.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottom initState wrapperStackSize) wrapperStackSize) ∧
        Saved initState finalState.data ∧
        finalState.data.zmms = initState.zmms ∧
        finalState.data.df = initState.df)
      ⟨initState, label NativeRustcX64.Wrapper.Bool.entryLabel⟩

/-- `WrapperBoolCorrectBy` of a run that reaches the return address (`Reaches`). -/
def WrapperBoolCorrect : Prop := WrapperBoolCorrectBy Reaches

/-- `WrapperBoolCorrectBy` of a call that returns (`ReturnsFrom`): with the return address outside
the wrapper and `verifyCodes`, the run stays in that code until it leaves it there. -/
def WrapperBoolCorrectReturns : Prop :=
  WrapperBoolCorrectBy (ReturnsFrom (NativeRustcX64.Wrapper.Bool.code :: verifyCodes))

/-- Full-memory invalid pointer/length rejection by x86-64 `sphincs_verify_checked`.
`ends` says how the call ends at the return address. -/
def WrapperCheckedInvalidCorrectBy (ends : CallEnd) : Prop :=
  ∀ [Host]
    {kChk : Nat} (_hChk : Placed NativeRustcX64.Wrapper.Checked.code kChk)
    (initState : MachineData) (retAddr : Int64) (errCode : Nat)
    (_hsp8 : (rspOf initState).toNat + 8 ≤ 2 ^ 64)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hErr : Native.SphincsVerifier.checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = some errCode),
    ends retAddr
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf initState + 8#64 ∧
        reg finalState.data .rax = BitVec.ofNat 64 errCode ∧
        SameOutside initState.dmem finalState.data.dmem (fun _ => False) ∧
        Saved initState finalState.data ∧
        finalState.data.zmms = initState.zmms ∧
        finalState.data.df = initState.df)
      ⟨initState, label NativeRustcX64.Wrapper.Checked.entryLabel⟩

/-- `WrapperCheckedInvalidCorrectBy` of a run that reaches the return address (`Reaches`). -/
def WrapperCheckedInvalidCorrect : Prop := WrapperCheckedInvalidCorrectBy Reaches

/-- `WrapperCheckedInvalidCorrectBy` of a call that returns (`ReturnsFrom`): with the return address outside
the wrapper, the run stays in that code until it leaves it there. -/
def WrapperCheckedInvalidCorrectReturns : Prop :=
  WrapperCheckedInvalidCorrectBy (ReturnsFrom [NativeRustcX64.Wrapper.Checked.code])

/-- Full-memory valid pointer/length execution of x86-64 `sphincs_verify_checked`.
`ends` says how the call ends at the return address. -/
def WrapperCheckedValidCorrectBy (ends : CallEnd) : Prop :=
  ∀ [Host]
    {kChk kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash kWots kTree : Nat}
    (_hChk : Placed NativeRustcX64.Wrapper.Checked.code kChk)
    (_hVerify : Placed Sphincs.SphincsVerify.code kVerify)
    (_hMemcpy : Placed Common.Memcpy.code kMemcpy)
    (_hMemset : Placed Common.Memset.code kMemset)
    (_hKeccakF : Placed Common.KeccakF.code kKeccakF)
    (_hUpdate : Placed Common.Update.code kUpdate)
    (_hFinalize : Placed Common.Finalize.code kFinalize)
    (_hHash : Placed Common.Hash.code kHash)
    (_hWots : Placed Sphincs.WotsLeaf.code kWots)
    (_hTree : Placed Sphincs.TreeFold.code kTree)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64)
    (_hValid : Native.SphincsVerifier.checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = none)
    (_hStackOk : StackOk initState wrapperStackSize)
    (_hRetAddr : BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (_hRoundConsts : WrapperReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState)
    (_hPkBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState)
    (_hMsgBuf : WrapperReadOnlyBuf initState.dmem (reg initState .rdx) msgBytes.toList initState)
    (_hSigBuf : WrapperReadOnlyBuf initState.dmem (reg initState .r8) sigBytes.toList initState)
    (_hGotSlots : GotAt initState wrapperStackSize [] ["sphincs_verify", "memcpy", "memset"]),
    ends retAddr
      (fun finalState ↦
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf initState + 8#64 ∧
        reg finalState.data .rax = (if _root_.Sphincs.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 0 else 1) ∧
        SameOutside initState.dmem finalState.data.dmem
          (InRange (stackBottom initState wrapperStackSize) wrapperStackSize) ∧
        Saved initState finalState.data ∧
        finalState.data.zmms = initState.zmms ∧
        finalState.data.df = initState.df)
      ⟨initState, label NativeRustcX64.Wrapper.Checked.entryLabel⟩

/-- `WrapperCheckedValidCorrectBy` of a run that reaches the return address (`Reaches`). -/
def WrapperCheckedValidCorrect : Prop := WrapperCheckedValidCorrectBy Reaches

/-- `WrapperCheckedValidCorrectBy` of a call that returns (`ReturnsFrom`): with the return address outside
the wrapper and `verifyCodes`, the run stays in that code until it leaves it there. -/
def WrapperCheckedValidCorrectReturns : Prop :=
  WrapperCheckedValidCorrectBy (ReturnsFrom (NativeRustcX64.Wrapper.Checked.code :: verifyCodes))

/-- **The end theorems of the x86-64 leanSPHINCS machine-code verifier and bindings wrappers.** The fields
named with `Returns` say that the call returns: with the return address outside the code it runs,
every execution stays in that code until it leaves it at the return address in the state
described. The others say that this state is reached. -/
structure Theorems : Prop where
  verifyCorrect : VerifyCorrect
  verifyConfined : VerifyConfined
  wrapperBoolConfined : WrapperBoolConfined
  wrapperBoolCorrect : WrapperBoolCorrect
  wrapperCheckedInvalid : WrapperCheckedInvalid
  wrapperCheckedInvalidCorrect : WrapperCheckedInvalidCorrect
  wrapperCheckedValidConfined : WrapperCheckedValidConfined
  wrapperCheckedValidCorrect : WrapperCheckedValidCorrect
  verifyCorrectReturns : VerifyCorrectReturns
  verifyConfinedReturns : VerifyConfinedReturns
  wrapperBoolConfinedReturns : WrapperBoolConfinedReturns
  wrapperBoolCorrectReturns : WrapperBoolCorrectReturns
  wrapperCheckedInvalidReturns : WrapperCheckedInvalidReturns
  wrapperCheckedInvalidCorrectReturns : WrapperCheckedInvalidCorrectReturns
  wrapperCheckedValidConfinedReturns : WrapperCheckedValidConfinedReturns
  wrapperCheckedValidCorrectReturns : WrapperCheckedValidCorrectReturns

end SphincsAsm.Statement.X64

end
