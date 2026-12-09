module

public import NativeRustcArm.SphincsVerify.Basic
public import NativeRustcArm.Code.Sphincs

/-!
# `FRAME` and the byte `1` in rustc's data

`frame_data`, `one_data`: the tables rustc's assembly holds at `frameLabel` and `oneLabel`, in the
program of the Sphincs functions (`NativeRustcArm.Sphincs.rodata`), are `FRAME` and the byte `1`.
So a loader that puts the program's data at its labels meets `Run.Pre`'s facts (`tableAt_of_dataAt`).
-/

namespace NativeRustcArm.SphincsVerifyProof

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

open NativeRustc

/-- `FRAME` is what rustc's data holds at its label. -/
public theorem frame_data : dataAt frameLabel NativeRustcArm.Sphincs.rodata =
    some NativeRustc.Sphincs.frame := by
  decide +kernel

/-- The byte `1` is what rustc's data holds at its label. -/
public theorem one_data : dataAt oneLabel NativeRustcArm.Sphincs.rodata = some [1] := by
  decide +kernel

end NativeRustcArm.SphincsVerifyProof
