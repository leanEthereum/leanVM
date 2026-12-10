module

public import NativeRustcVmArm.Field.Frame
public meta import NativeRustcVmArm.Field.Frame
public import NativeRustcVmArm.Code.Vm.EWSquare
public meta import NativeRustcVmArm.Code.Vm.EWSquare

/-!
# `EW::square`'s blocks, run by the symbolic executor

The prologue `b0` from `frameS 32` (ending in `bl ksquare`), `b1` from `regS` (ending in the second
`bl ksquare`), the epilogue `b2` from `epiS 32`.
-/

namespace NativeRustcVmArm.Field.EWSquare

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Field NativeRustcVmArm.Vm.EWSquare

set_option Elab.async false

sym_block run_b0 := exec b0 (frameS 32)
sym_block run_b1 := exec b1 regS
sym_block run_b2 := exec b2 (epiS 32)

end NativeRustcVmArm.Field.EWSquare
