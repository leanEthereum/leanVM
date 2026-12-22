module

public import NativeRustcVmArm.Field.Frame
public meta import NativeRustcVmArm.Field.Frame
public import Bridge.NativeRustcVmArm.Code.Vm.EWSqIter
public meta import Bridge.NativeRustcVmArm.Code.Vm.EWSqIter

/-!
# `EW::sq_iter`'s blocks, run by the symbolic executor

The prologue allocates the call's result at `[sp+8, sp+32)`. The loop copies that result
back to the argument. The epilogue is split between reading the argument and writing the
return slot so the two need not be apart.
-/

namespace NativeRustcVmArm.Field.EWSqIter

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Field NativeRustcVmArm.Vm.EWSqIter

set_option Elab.async false

sym_block run_b0 := exec b0 (frameS 64)
sym_block run_b1 := exec b1 regS
sym_block run_b2 := exec b2 regS
sym_block run_b3 := exec b3 (init [(64, true), (24, false)] (.ptr 0 0) [(.X20, .ptr 1 0)])
sym_block run_b4a := exec (b4.take 3) (init [(64, true), (24, false)] (.ptr 0 0) [(.X20, .ptr 1 0)])
sym_block run_b4b := exec (b4.drop 3) (init [(64, true), (24, false)] (.ptr 0 0) [(.X19, .ptr 1 0)])

end NativeRustcVmArm.Field.EWSqIter
