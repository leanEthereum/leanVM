module

public import NativeRustcVmArm.Field.Frame
public meta import NativeRustcVmArm.Field.Frame
public import Bridge.NativeRustcVmArm.Code.Vm.EWMul
public meta import Bridge.NativeRustcVmArm.Code.Vm.EWMul

/-!
# `EW::mul`'s blocks, run by the symbolic executor

The first three call blocks load one limb from each input. Split them between these loads so
each symbolic environment uses just one input region and does not assume the inputs disjoint.
The next three blocks form the mixed products; the last block folds and reduces all six.
-/

namespace NativeRustcVmArm.Field.EWMul

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Field NativeRustcVmArm.Vm.EWMul

@[expose] public def loadS (r : XReg) : SState :=
  init [(128, true), (24, false)] (.ptr 0 0) [(r, .ptr 1 0)]

set_option Elab.async false

sym_block run_b0a := exec (b0.take 9) (init [(128, true), (24, false)] (.ptr 0 128) [(.X1, .ptr 1 0)])
sym_block run_b0b := exec (b0.drop 9) (loadS .X2)
sym_block run_b1a := exec (b1.take 1) (loadS .X24)
sym_block run_b1b := exec (b1.drop 1) (loadS .X23)
sym_block run_b2a := exec (b2.take 1) (loadS .X24)
sym_block run_b2b := exec (b2.drop 1) (loadS .X23)
sym_block run_b3 := exec b3 (loadS .X19)
sym_block run_b4 := exec b4 (loadS .X19)
sym_block run_b5 := exec b5 (loadS .X19)
sym_block run_b6 := exec b6 (loadS .X19)

end NativeRustcVmArm.Field.EWMul
