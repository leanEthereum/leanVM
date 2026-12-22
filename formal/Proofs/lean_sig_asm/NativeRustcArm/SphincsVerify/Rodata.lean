module

public import NativeRustcArm.SphincsVerify.Basic
public import Bridge.NativeRustcArm.Code.Sphincs
public meta import Bridge.NativeRustcArm.Code.Sphincs

/-!
# `FRAME` in rustc's data

`frame_data`: the table rustc's assembly holds at `frameLabel`, in the program of the Sphincs
functions (`NativeRustcArm.Sphincs.rodata`), is `FRAME`.
So a loader that puts the program's data at its labels meets `Run.Pre`'s fact (`tableAt_of_dataAt`).
-/

namespace NativeRustcArm.SphincsVerifyProof

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

open NativeRustc

/-- `FRAME` is what rustc's data holds at its label. -/
public theorem frame_data : dataAt frameLabel NativeRustcArm.Sphincs.rodata =
    some NativeRustc.Sphincs.frame := by
  native_decide

end NativeRustcArm.SphincsVerifyProof
