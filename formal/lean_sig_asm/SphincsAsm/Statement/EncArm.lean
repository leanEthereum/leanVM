module

public import SphincsAsm.Statement.FileArm
public import Elf.Arm.EncMachine

/-!
# The statements for AArch64 `sphincs_verify` on the machine that decodes by the A64 encoding

`LoadedVerifyConfined` and `FileVerifyConfined` (`SphincsAsm.Statement.{BytesArm,FileArm}`) state
the contract of `sphincs_verify` on the byte machine of `Elf.Arm.ByteMachine`, whose step decodes
with `decodeArmWord`, the decoder of the linked-ELF checker. The statements here are the same
contract on the machine of `Elf.Arm.EncMachine`, whose step runs every instruction that the word at
the program counter encodes under `Encodes` (`Elf.Arm.Encoding`), the A64 encoding stated from the
Arm Architecture Reference Manual. `decodeArmWord` is then not part of what the machine does: it
is used only inside the checks `Loaded` and `strictCodeOk` that the statements take as hypotheses.
-/

@[expose] public section

namespace SphincsAsm.Statement.EncArm

open NativeRustc.Binary.Elf64
open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustcArm.Loader
open SphincsAsm.Statement SphincsAsm.Statement.Arm SphincsAsm.Statement.BinaryArm
open SphincsAsm.Statement.BytesArm

/-- `VerifyConfinedRunOn` for the machine of `Elf.Arm.EncMachine`, which decodes by `Encodes`. -/
def VerifyConfinedEncOn (code : CodeMem) [NativeRustcArm.Host] : Prop :=
  VerifyConfinedRunOn EncMachine.Run code

/-- **The contract of `sphincs_verify` on the machine that decodes by the A64 encoding.**
`LoadedVerifyConfined` with `VerifyConfinedEncOn` in place of `VerifyConfinedBytesOn`: let `lay` be
a layout that passes the structural checks for `closedSpec`, and `code` a code memory that holds,
at the address `lay` gives each of the nine functions, bytes that `matchArmProgram` accepts for it
under the label table of `lay`. Then the three tables and the entry of `sphincs_verify` are at
their addresses in `lay`, and `VerifyConfinedEncOn code` holds. -/
def LoadedVerifyConfinedEnc : Prop :=
  ∀ (lay : ArmElfLayout) (hst : lay.structuralOk closedSpec = true) (code : CodeMem),
    Loaded code (tableLookup (lay.labelTable closedSpec)) (lay.placedFns closedSpec) →
    letI : NativeRustcArm.Host := mkArmHost closedSpec lay hst
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    (oneByteAddr = (Int64.ofNat (lay.rodataAddrs.getD 1 0)).toBitVec) ∧
    (frameAddr = (Int64.ofNat (lay.rodataAddrs.getD 2 0)).toBitVec) ∧
    (label NativeRustcArm.Sphincs.SphincsVerify.entryLabel = Int64.ofNat (lay.codeAddrs.getD 0 0)) ∧
    VerifyConfinedEncOn code

/-- **The contract of `sphincs_verify` on a loaded file, on the machine that decodes by the A64
encoding.** `FileVerifyConfined` with `VerifyConfinedEncOn` in place of `VerifyConfinedBytesOn`:
let `f` be a static executable that passes `strictCodeOk` for `closedSpec` at the layout `lay`.
Then the three tables and the entry of `sphincs_verify` are at their addresses in `lay`, and
`VerifyConfinedEncOn` holds of the memory of the loaded file. -/
def FileVerifyConfinedEnc : Prop :=
  ∀ (f : File) (lay : ArmElfLayout) (hst : lay.structuralOk closedSpec = true),
    isStaticExec f = true →
    strictCodeOk closedSpec f lay = true →
    letI : NativeRustcArm.Host := mkArmHost closedSpec lay hst
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    (oneByteAddr = (Int64.ofNat (lay.rodataAddrs.getD 1 0)).toBitVec) ∧
    (frameAddr = (Int64.ofNat (lay.rodataAddrs.getD 2 0)).toBitVec) ∧
    (label NativeRustcArm.Sphincs.SphincsVerify.entryLabel = Int64.ofNat (lay.codeAddrs.getD 0 0)) ∧
    VerifyConfinedEncOn (loadMem f)

/-- **The contract of `sphincs_verify` on the bytes of a file, on the machine that decodes by the
A64 encoding.** `FileVerifyConfinedEnc` for the file that `parse` gives from `elfBytes`. -/
def FileBytesVerifyConfinedEnc : Prop :=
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
    VerifyConfinedEncOn (loadMem f)

end SphincsAsm.Statement.EncArm

end
