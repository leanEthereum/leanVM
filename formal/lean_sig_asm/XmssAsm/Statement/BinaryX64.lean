module

public import XmssAsm.Statement.X64
public import Elf.X64.BinaryBridge
public import NativeRustcX64.Code.Xmss.Names

/-!
# Linked-ELF binary verification statement for x86-64 leanXMSS

Specifies `xmssX64ElfSpec` (the 7 proved functions, the round constants' `.rodata` table, the
RELRO-protected GOT slots, hidden-symbol `.dynsym` non-export, and the dead labels `deadLabels`)
and states `LinkedElfVerifyConfined`: for any raw ELF64 `ByteArray` that the pure Lean validator
`verifyX64Elf` accepts, the constructed Kraken `Host` satisfies the conclusion of `VerifyConfined`.
-/

@[expose] public section

namespace XmssAsm.Statement.BinaryX64

open NativeRustc NativeRustcX64 NativeRustcX64.BinaryBridge
open LeanVM.Protocol.KeccakHash XmssAsm.Statement XmssAsm.Statement.X64

/-- The labels the proved code refers to outside its functions and the round constants: the panic
entries it calls. A linked ELF may place them anywhere. -/
def deadLabels : List String :=
  [ Xmss.Symbols.trap0Label,
    Xmss.Symbols.trap1Label ]

/-- Binary ELF64 specification for x86-64 `xmss_verify`. -/
def xmssX64ElfSpec : X64ElfSpec where
  codeFns :=
    [ (Xmss.XmssVerify.entryLabel, Xmss.XmssVerify.code),
      (Common.Memcpy.entryLabel, Common.Memcpy.code),
      (Common.Memset.entryLabel, Common.Memset.code),
      (Common.KeccakF.entryLabel, Common.KeccakF.code),
      (Common.Update.entryLabel, Common.Update.code),
      (Common.Finalize.entryLabel, Common.Finalize.code),
      (Common.Hash.entryLabel, Common.Hash.code) ]
  rodataSecs := [ (NativeRustcX64.roundConstantsLabel, roundConstsBytes) ]
  gotSyms := [ Common.Memcpy.entryLabel, Common.Memset.entryLabel ]
  hiddenSyms :=
    let base := [ Xmss.XmssVerify.entryLabel ]
    base ++ base.map (fun s => "__leanvm_proved_" ++ s)
  allowExt := fun l => deadLabels.contains l

/-- The conclusion of `VerifyConfined` on the host `Host`, without its `Placed` hypotheses: the
confined correctness, write framing and System V ABI preservation of `xmss_verify`. -/
def VerifyConfinedOn [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize) (sigBytes : Vector UInt8 sigSize)
    (initState : MachineData) (retAddr : Int64),
    StackOk initState xmssStackSize →
    BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) →
    ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState (xmssStackSize + retAddrSize) →
    ReadOnlyBuf initState.dmem (reg initState .rdi) pkBytes.toList initState (xmssStackSize + retAddrSize) →
    ReadOnlyBuf initState.dmem (reg initState .rsi) msgBytes.toList initState (xmssStackSize + retAddrSize) →
    ReadOnlyBuf initState.dmem (reg initState .rdx) sigBytes.toList initState (xmssStackSize + retAddrSize) →
    GotAt initState xmssStackSize [] ["memcpy", "memset"] →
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
        reg finalState.data .rax = (if LeanXmss.verifyWithKeccak ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0) ∧
        SameOutside confinedState.dmem finalState.data.dmem
          (InRange (stackBottom confinedState xmssStackSize) xmssStackSize) ∧
        Saved confinedState finalState.data ∧
        finalState.data.zmms = confinedState.zmms ∧
        finalState.data.df = confinedState.df)
      ⟨confinedState, label NativeRustcX64.Xmss.XmssVerify.entryLabel⟩

/-- End-to-end linked-ELF statement for x86-64: for any ELF64 byte array `elfBytes` and layout
`lay` that `verifyX64Elf` accepts against `xmssX64ElfSpec`, the `Host` that `mkX64Host` builds from
the specification's proved programs and `lay` (at unshifted ELF virtual addresses, `loadBias = 0`;
a live `ET_DYN` load runs shifted by the loader's load bias) puts the round constants' label at its
address in `lay`, and satisfies the conclusion of `VerifyConfined` (`VerifyConfinedOn`).

The statement is a layout instance of that theorem. Its proof uses only the structural part of
acceptance (`verifyX64Elf_layout`): the `Host` holds the proved programs at the addresses of
`lay`, whatever `elfBytes` holds. That the bytes of `elfBytes` decode to these programs at these
addresses, and the `.rodata`, GOT and segment checks, are executable checks of
`verifyX64ElfBytes` that no theorem uses. -/
def LinkedElfVerifyConfined : Prop :=
  ∀ (elfBytes : ByteArray) (lay : X64ElfLayout)
    (hok : verifyX64Elf xmssX64ElfSpec elfBytes lay = .ok ()),
    letI : Host := mkX64Host xmssX64ElfSpec lay (verifyX64Elf_structuralOk hok)
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    VerifyConfinedOn

end XmssAsm.Statement.BinaryX64

end
