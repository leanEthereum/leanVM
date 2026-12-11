module

public import SphincsAsm.Statement.BytesArm
public import Elf.Arm.Loader

/-!
# The file statement for AArch64 `sphincs_verify`

`LoadedVerifyConfined` (`SphincsAsm.Statement.BytesArm`) states the contract of `sphincs_verify` for
a code memory that is assumed to hold accepted bytes. `FileVerifyConfined` states it for a file: for
any ELF file (a `File`, which `NativeRustc.Binary.Elf64.parse` gives from the bytes of a file) that
is a static executable (`Loader.isStaticExec`) and passes `Loader.strictCodeOk` for `closedSpec` at
a layout, every run of the byte machine over the memory of
the loaded file (`Loader.loadMem`) from the entry of `sphincs_verify` reaches the postcondition of
`VerifyConfined`.

`checkLinkedElfArm (sphincsArmElfSpecFor .none)`, the check of the shipping specification, does not
give `strictCodeOk closedSpec`: it leaves each reference to a label of `NativeRustcArm.deadLabels`
unchecked, and `closedSpec` gives each of those labels an address and checks every reference
against it. `strictCodeOk closedSpec` is that closing check, on the code alone.
-/

@[expose] public section

namespace SphincsAsm.Statement.FileArm

open NativeRustc.Binary.Elf64
open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustcArm.Loader
open SphincsAsm.Statement SphincsAsm.Statement.Arm SphincsAsm.Statement.BinaryArm
open SphincsAsm.Statement.BytesArm

/-- **The contract of `sphincs_verify` on a loaded file.** Let `f` be a static executable that
passes `strictCodeOk` for `closedSpec` at the layout `lay`. Then the three tables
and the entry of `sphincs_verify` are at their addresses in `lay`, and `VerifyConfinedBytesOn` holds
of the memory of the loaded file.

The `Host` of the statement gives the labels their addresses; the machine that runs is the byte
machine, over the bytes of the file. -/
def FileVerifyConfined : Prop :=
  ∀ (f : File) (lay : ArmElfLayout) (hst : lay.structuralOk closedSpec = true),
    isStaticExec f = true →
    strictCodeOk closedSpec f lay = true →
    letI : NativeRustcArm.Host := mkArmHost closedSpec lay hst
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    (oneByteAddr = (Int64.ofNat (lay.rodataAddrs.getD 1 0)).toBitVec) ∧
    (frameAddr = (Int64.ofNat (lay.rodataAddrs.getD 2 0)).toBitVec) ∧
    (label NativeRustcArm.Sphincs.SphincsVerify.entryLabel = Int64.ofNat (lay.codeAddrs.getD 0 0)) ∧
    VerifyConfinedBytesOn (loadMem f)

/-- **The contract of `sphincs_verify` on the bytes of a file.** `FileVerifyConfined` for the file
that `parse` gives from `elfBytes`: if the bytes parse to a static executable that passes
`strictCodeOk` for `closedSpec` at `lay`, then the tables and the entry are at their addresses in
`lay` and `VerifyConfinedBytesOn` holds of the memory of the loaded file. `FileVerifyConfined`
implies it. -/
def FileBytesVerifyConfined : Prop :=
  ∀ (elfBytes : ByteArray) (f : File) (lay : ArmElfLayout)
    (hst : lay.structuralOk closedSpec = true),
    parse elfBytes = .ok f →
    isStaticExec f = true →
    strictCodeOk closedSpec f lay = true →
    letI : NativeRustcArm.Host := mkArmHost closedSpec lay hst
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    (oneByteAddr = (Int64.ofNat (lay.rodataAddrs.getD 1 0)).toBitVec) ∧
    (frameAddr = (Int64.ofNat (lay.rodataAddrs.getD 2 0)).toBitVec) ∧
    (label NativeRustcArm.Sphincs.SphincsVerify.entryLabel = Int64.ofNat (lay.codeAddrs.getD 0 0)) ∧
    VerifyConfinedBytesOn (loadMem f)

end SphincsAsm.Statement.FileArm

end
