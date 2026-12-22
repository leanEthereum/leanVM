module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.ColumnWeight
public meta import Bridge.NativeRustcVmArm.Code.Vm.ColumnWeight

/-!
# `column_weight`'s blocks, run by the symbolic executor

- `entryS`, at `b0`: region 0 the 1632-byte frame below SP.
- `retS`, for the branch, equality evaluation and epilogue: region 0 the frame (SP),
  region 1 the `Option<EW>` X19 points to.
-/

namespace NativeRustcVmArm.Ring.Column

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.ColumnWeight

@[expose] public section

/-- At the entry: the frame (region 0). -/
def entryS : SState := init [(1632, true)] (.ptr 0 1632)

/-- After a call: the frame (region 0, SP), the output (region 1, X19). -/
def retS : SState := init [(1632, true), (32, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 retS
sym_block run_b2 := exec b2 retS
sym_block run_b3 := exec b3 retS
sym_block run_b4 := exec b4 retS

end NativeRustcVmArm.Ring.Column
