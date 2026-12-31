module

public import NativeRustcVmArm.Layout.Common
public import Bridge.NativeRustcVmArm.Code.Vm.LayoutWPlacement
public meta import Bridge.NativeRustcVmArm.Code.Vm.LayoutWPlacement
public meta import NativeRustcVmArm.Layout.Common

/-!
# `LayoutW::placement`'s block, run by the symbolic executor

From `entryS`: region 0 the layout's first `272` bytes from `x0`, the `PlacementAt` of `QKECCAK` at
their offset `635`. `b0` returns the variable count and the index, or zeros when `present` is `0`.
-/

namespace NativeRustcVmArm.Layout.LayoutWPlacement

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.LayoutWPlacement NativeRustcVmArm.Layout

@[expose] public section

/-- At the entry: region 0 the layout's first `272` bytes, from `x0`. -/
def entryS : SState := init [(272, false)] .sp [(.X0, .ptr 0 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS

end NativeRustcVmArm.Layout.LayoutWPlacement
