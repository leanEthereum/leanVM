module

public import NativeRustcVmArm.Field.Frame
public meta import NativeRustcVmArm.Field.Frame
public import Bridge.NativeRustcVmArm.Code.Vm.FieldKsquare
public meta import Bridge.NativeRustcVmArm.Code.Vm.FieldKsquare

/-!
# `ksquare`'s block, run by the symbolic executor

`ksquare` is one straight-line block (`b0`), a leaf with no frame, run from `frameS 0`.
-/

namespace NativeRustcVmArm.Field.Ksquare

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Field NativeRustcVmArm.Vm.FieldKsquare

set_option Elab.async false

sym_block run_b0 := exec b0 (frameS 0)

end NativeRustcVmArm.Field.Ksquare
