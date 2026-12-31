module

public import NativeRustcVmArm.Field.Frame
public meta import NativeRustcVmArm.Field.Frame
public import Bridge.NativeRustcVmArm.Code.Vm.EWSquare
public meta import Bridge.NativeRustcVmArm.Code.Vm.EWSquare

/-!
# `EW::square`'s blocks, run by the symbolic executor

The first three blocks read one input limb each and call `ksquare`. The last block folds
the cubic square into three limbs, stores them, and releases the frame.
-/

namespace NativeRustcVmArm.Field.EWSquare

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Field NativeRustcVmArm.Vm.EWSquare

set_option Elab.async false

sym_block run_b0 := exec b0 (init [(32, true), (24, false)] (.ptr 0 32) [(.X1, .ptr 1 0)])
sym_block run_b1 := exec b1 (init [(32, true), (24, false)] (.ptr 0 0) [(.X19, .ptr 1 0)])
sym_block run_b2 := exec b2 (init [(32, true), (24, false)] (.ptr 0 0) [(.X19, .ptr 1 0)])
sym_block run_b3 := exec b3 (init [(32, true), (24, false)] (.ptr 0 0) [(.X20, .ptr 1 0)])

end NativeRustcVmArm.Field.EWSquare
