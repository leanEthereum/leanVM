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
  intro elfBytes f lay hst _ _ hcode
  exact SphincsAsm.BytesArm.loadedVerifyConfined lay hst (loadMem f) (loaded_of_strictCodeOk hcode)

end SphincsAsm.FileArm

/-- info: 'SphincsAsm.FileArm.fileVerifyConfined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SphincsAsm.FileArm.fileVerifyConfined
