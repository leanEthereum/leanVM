module

public import SphincsAsm.BytesArm
public import SphincsAsm.Statement.FileArm
public import Elf.Arm.Loader.File

/-!
# The contract of AArch64 `sphincs_verify` on a loaded file

Proves `SphincsAsm.Statement.FileArm.FileVerifyConfined` from `loadedVerifyConfined` and the file
theorem (`NativeRustcArm.Loader.loaded_of_strictCodeOk`), and pins its axioms.
-/

public section

namespace SphincsAsm.FileArm

open NativeRustc.Binary.Elf64
open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustcArm.Loader
open SphincsAsm.Statement.BytesArm SphincsAsm.Statement.FileArm

/-- **The contract of `sphincs_verify` on a loaded file**: `FileVerifyConfined`. -/
theorem fileVerifyConfined : FileVerifyConfined := by
  intro f lay hst _ hcode
  exact SphincsAsm.BytesArm.loadedVerifyConfined lay hst (loadMem f) (loaded_of_strictCodeOk hcode)

/-- **The contract of `sphincs_verify` on the bytes of a file**: `FileBytesVerifyConfined`, from
`fileVerifyConfined`. The witness of `SphincsAsm.Witness.FileArm` is of `FileVerifyConfined`: the
Lean kernel cannot run `parse`, so no kernel-checked file meets the parse hypothesis here, and
`run-bytes-arm` checks it on a file when it runs. -/
theorem fileBytesVerifyConfined : FileBytesVerifyConfined :=
  fun _ f lay hst _ hstatic hcode => fileVerifyConfined f lay hst hstatic hcode

/-- `FileVerifyConfined` for the bytes of a file that `checkLinkedElfArm` also accepts for the
shipping specification: the form in which a caller that has run both checks uses it. -/
theorem fileVerifyConfined_of_checks {elfBytes : ByteArray} {f : File} {lay0 lay : ArmElfLayout}
    (hst : lay.structuralOk closedSpec = true) (_hp : parse elfBytes = .ok f)
    (_hship : checkLinkedElfArm (SphincsAsm.Statement.BinaryArm.sphincsArmElfSpecFor .none) elfBytes =
      .ok lay0)
    (hstatic : isStaticExec f = true) (hcode : strictCodeOk closedSpec f lay = true) :
    letI : NativeRustcArm.Host := mkArmHost closedSpec lay hst
    VerifyConfinedBytesOn (loadMem f) :=
  (fileVerifyConfined f lay hst hstatic hcode).2.2.2.2

end SphincsAsm.FileArm

/-- info: 'SphincsAsm.FileArm.fileVerifyConfined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.FileArm.fileVerifyConfined

/-- info: 'SphincsAsm.FileArm.fileBytesVerifyConfined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.FileArm.fileBytesVerifyConfined
