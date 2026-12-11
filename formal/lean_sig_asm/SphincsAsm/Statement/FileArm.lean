module

public import SphincsAsm.Statement.BytesArm
public import Elf.Arm.Loader

/-!
# The file statement for AArch64 `sphincs_verify`

`LoadedVerifyConfined` (`SphincsAsm.Statement.BytesArm`) states the contract of `sphincs_verify` for
a code memory that is assumed to hold accepted bytes, with the three tables it reads assumed in the
data memory. `FileVerifyConfined` states it for a file: for any ELF file (a `File`, which
`NativeRustc.Binary.Elf64.parse` gives from the bytes of a file) that is a static executable
(`Loader.isStaticExec`) and passes `Loader.strictFileOk` for `closedSpec` at a layout, every run of
the byte machine over the memory of the loaded file (`Loader.loadMem`) from the entry of
`sphincs_verify` reaches the postcondition of `VerifyConfined`.

The code and the tables both come from the file. `strictFileOk` checks that the file holds the nine
functions (`Loader.strictCodeOk`) and the three tables (`Loader.strictRodataOk`) at their addresses
in the layout. The machine keeps code and data apart, so the statement says of the entry state that
its data memory holds, on the bytes of each table, the bytes of the loaded file (`TablesFromFile`):
that a kernel which maps the file leaves them there is the loader model, and it is assumed. That the
bytes are the round constants, the one byte and the framed context is not assumed: it follows from
the check.

`checkLinkedElfArm (sphincsArmElfSpecFor .none)`, the check of the shipping specification, does not
give `strictFileOk closedSpec`: it leaves each reference to a label of `NativeRustcArm.deadLabels`
unchecked, and `closedSpec` gives each of those labels an address and checks every reference
against it.

The statement is of `sphincs_verify` alone: it does not cover the bindings wrappers that
`LinkedElfVerifyConfined` covers on the host.
-/

@[expose] public section

namespace SphincsAsm.Statement.FileArm

open NativeRustc.Binary.Elf64
open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustcArm.Loader
open SphincsAsm.Statement SphincsAsm.Statement.Arm SphincsAsm.Statement.BinaryArm
open SphincsAsm.Statement.BytesArm

/-- The table `bytes` at the address `va` is in the entry state `s` as the loader left it: on its
bytes the data memory of `s` holds the bytes of the loaded file `f`, and they are apart from the
stack of `sphincs_verify`. -/
def TableFromFile (f : File) (s : MachineData) (va : Nat) (bytes : List UInt8) : Prop :=
  DataFromFile f s.dmem va bytes.length ∧
    Apart (BitVec.ofNat 64 va) bytes.length (stackBottom s sphincsStackSize) sphincsStackSize

/-- The three tables `sphincs_verify` reads are in the entry state `s` as the loader left them
(`TableFromFile`), at the addresses `lay` gives them: the Keccak round constants, the one byte and
the framed context. -/
def TablesFromFile (f : File) (lay : ArmElfLayout) (s : MachineData) : Prop :=
  TableFromFile f s (lay.rodataAddrs.getD 0 0) roundConstsBytes ∧
  TableFromFile f s (lay.rodataAddrs.getD 1 0) oneByteBytes ∧
  TableFromFile f s (lay.rodataAddrs.getD 2 0) frameBytes

/-- `VerifyConfinedRunOn` for the byte machine of `Elf.Arm.ByteMachine` over the memory of the
loaded file `f`, with the tables taken from the file (`TablesFromFile`). -/
def VerifyConfinedFileOn (f : File) (lay : ArmElfLayout) [NativeRustcArm.Host] : Prop :=
  VerifyConfinedRunOn ByteMachine.Run (loadMem f) (TablesFromFile f lay)

/-- **The contract of `sphincs_verify` on a loaded file.** Let `f` be a static executable that
passes `strictFileOk` for `closedSpec` at the layout `lay`. Then the three tables and the entry of
`sphincs_verify` are at their addresses in `lay`, and `VerifyConfinedFileOn` holds: from an entry
state whose data memory holds the file's bytes on the three tables, every run of the byte machine
over the bytes of the file returns the verdict of `Sphincs.verifyWithKeccak`.

The `Host` of the statement gives the labels their addresses; the machine that runs is the byte
machine, over the bytes of the file. -/
def FileVerifyConfined : Prop :=
  ∀ (f : File) (lay : ArmElfLayout) (hst : lay.structuralOk closedSpec = true),
    isStaticExec f = true →
    strictFileOk closedSpec f lay = true →
    letI : NativeRustcArm.Host := mkArmHost closedSpec lay hst
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    (oneByteAddr = (Int64.ofNat (lay.rodataAddrs.getD 1 0)).toBitVec) ∧
    (frameAddr = (Int64.ofNat (lay.rodataAddrs.getD 2 0)).toBitVec) ∧
    (label NativeRustcArm.Sphincs.SphincsVerify.entryLabel = Int64.ofNat (lay.codeAddrs.getD 0 0)) ∧
    VerifyConfinedFileOn f lay

/-- **The contract of `sphincs_verify` on the bytes of a file.** `FileVerifyConfined` for the file
that `parse` gives from `elfBytes`: if the bytes parse to a static executable that passes
`strictFileOk` for `closedSpec` at `lay`, then the tables and the entry are at their addresses in
`lay` and `VerifyConfinedFileOn` holds. `FileVerifyConfined` implies it. -/
def FileBytesVerifyConfined : Prop :=
  ∀ (elfBytes : ByteArray) (f : File) (lay : ArmElfLayout)
    (hst : lay.structuralOk closedSpec = true),
    parse elfBytes = .ok f →
    isStaticExec f = true →
    strictFileOk closedSpec f lay = true →
    letI : NativeRustcArm.Host := mkArmHost closedSpec lay hst
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    (oneByteAddr = (Int64.ofNat (lay.rodataAddrs.getD 1 0)).toBitVec) ∧
    (frameAddr = (Int64.ofNat (lay.rodataAddrs.getD 2 0)).toBitVec) ∧
    (label NativeRustcArm.Sphincs.SphincsVerify.entryLabel = Int64.ofNat (lay.codeAddrs.getD 0 0)) ∧
    VerifyConfinedFileOn f lay

end SphincsAsm.Statement.FileArm

end
