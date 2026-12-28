module

public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.ColumnWeight
public import Bridge.NativeRustcVmX64.Code.Vm.ColumnWeight.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EqEval.Names
public import Bridge.NativeRustcVmX64.Code.Vm.StackPoint.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.ColumnWeight
public meta import NativeRustcVmX64.Transcript.Frame

/-!
# `column_weight`'s blocks, run by the symbolic executor (x86-64)

Region 0 contains the outgoing return address, 66 cubic elements (from offset 8), saved RBX,
and the incoming return address. Region 1 contains the two argument words immediately above
the incoming return address. Region 2 is the 32-byte `Option<EW>` output.

The prologue clears the array and calls `stack_point`. Its success branch calls `eq_eval` with
the payload at `out + 8` as destination. The two epilogues write just the option tag.
-/

namespace NativeRustcVmX64.Ring.Column

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.ColumnWeight NativeRustcVmX64.Transcript

@[expose] public section

/-- The frame's slots. -/
def slots : Slots := [(1592, .rbx)]

def entryS : SState :=
  init [1608, 16, 32] [(.rsp, .ptr 0 1600), (.rdi, .ptr 2 0)]

def midS : SState :=
  init [1608, 16, 32] [(.rsp, .ptr 0 8), (.rbx, .ptr 2 0)] [] []
    [(.ptr 0 1616, 1, 8), (.ptr 0 1608, 1, 0)]

def branchS : SState := after b1 midS

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 midS
sym_block run_b2 := exec b2 branchS
sym_block run_b3 := exec b3 midS
sym_block run_b4 := exec b4 midS

public theorem exit_b0 : exec b0 entryS =
    some (after b0 entryS, .call NativeRustcVmX64.Vm.StackPoint.entryLabel) :=
  run_b0.trans (by rw [after_eq run_b0])

public theorem exit_b1 : exec b1 midS =
    some (branchS, .cond (SBool.cmp .eq .W64 (.reg .rax) (.lit 1)).not label_1) :=
  run_b1.trans (by rw [show branchS = _ from after_eq run_b1])

public theorem exit_b2 : exec b2 branchS =
    some (after b2 branchS, .call NativeRustcVmX64.Vm.EqEval.entryLabel) :=
  run_b2.trans (by rw [after_eq run_b2])

public theorem prologue_facts :
    ProOk 1600 0 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 1600) ∧
    (after b0 entryS).reg .rdi = some (.reg .rsi) ∧
    (after b0 entryS).reg .rsi = some (.reg .rdx) ∧
    (after b0 entryS).reg .rdx = some (.reg .rcx) ∧
    (after b0 entryS).reg .rcx = some (.reg .r8) ∧
    (after b0 entryS).reg .r8 = some (.reg .r9) ∧
    (after b0 entryS).reg .r9 = some (.ptr 0 8) ∧
    (after b0 entryS).reg .rbx = some (.ptr 2 0) := by
  rw [after_eq run_b0]
  decide +kernel

public theorem eqCall_facts :
    MidOk 1600 0 slots (after b2 branchS) = true ∧
    (∀ w ∈ (after b2 branchS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b2 branchS).reg .rdi = some (.ptr 2 8) ∧
    (after b2 branchS).reg .rsi = some (.ptr 0 8) ∧
    (after b2 branchS).reg .rdx = some (.reg .rdx) ∧
    (after b2 branchS).reg .rcx = some (.load 1 0 8) ∧
    (after b2 branchS).reg .r8 = some (.load 1 8 8) ∧
    (after b2 branchS).reg .rbx = some (.ptr 2 0) := by
  rw [after_eq run_b2]
  decide +kernel

public theorem some_facts :
    EpiOk 1600 slots (after b3 midS) = true ∧
    (∀ i < 8, findWrite 2 i (after b3 midS).mem = some (.lit 1, i)) ∧
    ∀ w ∈ (after b3 midS).mem, w.r = 2 ∧ w.off + w.n ≤ 8 := by
  decide +kernel

public theorem none_facts :
    EpiOk 1600 slots (after b4 midS) = true ∧
    (∀ i < 8, findWrite 2 i (after b4 midS).mem = some (.lit 0, i)) ∧
    ∀ w ∈ (after b4 midS).mem, w.r = 2 ∧ w.off + w.n ≤ 8 := by
  decide +kernel

end NativeRustcVmX64.Ring.Column
