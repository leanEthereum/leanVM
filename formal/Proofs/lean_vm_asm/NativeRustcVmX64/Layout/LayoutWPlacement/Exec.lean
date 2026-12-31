module

public import NativeRustcVmX64.Layout.Common
public import Bridge.NativeRustcVmX64.Code.Vm.LayoutWPlacement
public meta import Bridge.NativeRustcVmX64.Code.Vm.LayoutWPlacement
public meta import NativeRustcVmX64.Layout.Common

/-!
# `LayoutW::placement`'s blocks, run by the symbolic executor (x86-64)

`entryS`, at the entry: region 0 the first `272` bytes of the layout. `b0` loads the placement's
`present` into RAX and RDX and branches to `b2` when it is `0`; else `b1` loads the variable count
and the index and falls into `b2`, the `ret`, run from `retS`.
-/

namespace NativeRustcVmX64.Layout.LayoutWPlacement

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.LayoutWPlacement
open NativeRustcVmX64.Transcript (after after_eq exec_after EpiOk)

@[expose] public section

/-- At the entry: region 0 the layout's first `272` bytes, through the placement of `qkeccak`. -/
def entryS : SState := init [272] [(.rdi, .ptr 0 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b2 := exec b2 retS

public theorem ok_b0 : keeps entryS (after b0 entryS) = true ∧ (after b0 entryS).mem = [] ∧
    (after b0 entryS).reg .rsp = some (.reg .rsp) ∧
    (after b0 entryS).reg .rax = some (.load 0 248 8) ∧
    (after b0 entryS).reg .rdx = some (.load 0 248 8) := by
  decide +kernel

public theorem ok_b1 : keeps entryS (after b1 (after b0 entryS)) = true ∧
    (after b1 (after b0 entryS)).mem = [] ∧
    (after b1 (after b0 entryS)).reg .rsp = some (.reg .rsp) ∧
    (after b1 (after b0 entryS)).reg .rax = some (.load 0 256 8) ∧
    (after b1 (after b0 entryS)).reg .rdx = some (.load 0 264 8) := by
  decide +kernel

public theorem ok_b2 : EpiOk 0 [] (after b2 retS) = true ∧ (after b2 retS).mem = [] ∧
    (after b2 retS).reg .rax = some (.reg .rax) ∧ (after b2 retS).reg .rdx = some (.reg .rdx) := by
  decide +kernel

end NativeRustcVmX64.Layout.LayoutWPlacement
