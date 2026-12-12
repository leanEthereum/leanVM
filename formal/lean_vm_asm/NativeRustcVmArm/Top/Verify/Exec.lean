module

public import NativeRustcVmArm.Top.Frame
public import NativeRustcVmArm.Code.Vm.Verify
public meta import NativeRustcVmArm.Code.Vm.Verify

/-!
# `verify`'s blocks, run by the symbolic executor

`verify` (`stp x29, x30, [sp, #-64]!`, `sub sp, sp, #720`: a 784-byte frame, the `TState` at its
byte 0, the IV at its byte 688, the prologue's eight slots at its bytes 720 to 783): the states its
proof starts blocks from and the executor's results (`run_*`):
- `entryS`, at the entry (`b0`: the prologue, the program's first four words, region 1, copied as
  the IV, ending in `bl seed`): region 0 the frame;
- `bodyS`, after `seed` (`b1`: `TState::new`'s fields past the lanes, ending in
  `bl verify_execution`) and after it (`b2`: the verdict, the epilogue): region 0 the frame (SP).
-/

namespace NativeRustcVmArm.Top.Verify

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Verify

@[expose] public section

/-- At the entry: the frame (region 0) and the program's first four words (region 1, X0). -/
def entryS : SState := init [(784, true), (32, false)] (.ptr 0 784) [(.X0, .ptr 1 0)]

/-- After `seed`: the frame (region 0). -/
def bodyS : SState := init [(784, true)] (.ptr 0 0)

/-- The prologue's slots in the frame. -/
def slots : List (Nat × XReg) :=
  [(720, .X29), (728, .X30), (736, .X24), (744, .X23), (752, .X22), (760, .X21), (768, .X20),
    (776, .X19)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 bodyS
sym_block run_b2 := exec b2 bodyS

public theorem b0_slots : ∀ p ∈ slots, ∀ i < 8,
    findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i) := by
  decide +kernel

public theorem b0_mem : ∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ 688 ≤ w.off ∧ w.off + w.n ≤ 784 := by
  decide +kernel

public theorem b0_words : ∀ q < 4, ∀ i < 8, findWrite 0 ((688 + 8 * q) + i) (after b0 entryS).mem =
    some (.load 1 (8 * q) 8, i) := by
  decide +kernel

public theorem b0_regs : ∀ r ∈ [XReg.X25, .X26, .X27, .X28],
    (after b0 entryS).reg r = some (.reg r) := by
  decide +kernel

public theorem b0_args : (after b0 entryS).reg .X0 = some (.ptr 0 0) ∧
    (after b0 entryS).reg .X1 = some (.ptr 0 688) ∧ (after b0 entryS).reg .X2 = some (.reg .X2) ∧
    (after b0 entryS).reg .X19 = some (.reg .X5) ∧ (after b0 entryS).reg .X20 = some (.reg .X2) ∧
    (after b0 entryS).reg .X21 = some (.ptr 1 0) ∧ (after b0 entryS).reg .X22 = some (.reg .X1) ∧
    (after b0 entryS).reg .X23 = some (.reg .X4) ∧ (after b0 entryS).reg .X24 = some (.reg .X3) := by
  decide +kernel

public theorem b1_keeps : keepsRegs bodyS (after b1 bodyS) calleeRegs = true := by
  decide +kernel

public theorem b1_mem : ∀ w ∈ (after b1 bodyS).mem, w.r = 0 ∧ 200 ≤ w.off ∧ w.off + w.n ≤ 688 := by
  decide +kernel

public theorem b1_words :
    (∀ i < 8, findWrite 0 (296 + i) (after b1 bodyS).mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 0 (304 + i) (after b1 bodyS).mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 0 (680 + i) (after b1 bodyS).mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 0 (328 + i) (after b1 bodyS).mem = some (.reg .X24, i)) ∧
    (∀ i < 8, findWrite 0 (336 + i) (after b1 bodyS).mem = some (.reg .X23, i)) := by
  decide +kernel

public theorem b1_args : (after b1 bodyS).reg .X0 = some (.ptr 0 0) ∧
    (after b1 bodyS).reg .X1 = some (.reg .X21) ∧ (after b1 bodyS).reg .X2 = some (.reg .X22) ∧
    (after b1 bodyS).reg .X3 = some (.reg .X20) ∧ (after b1 bodyS).reg .X4 = some (.reg .X19) := by
  decide +kernel

public theorem b2_x0 : (after b2 bodyS).reg .X0 = some (.ite
    (SBool.cmp .eq .W64 (.load 0 336 8) (.lit 0)).not (.lit 0) (.un .trunc .W32 (.reg .X0))) := by
  decide +kernel

public theorem b2_restores : restores slots 784 (after b2 bodyS) = true ∧
    (after b2 bodyS).mem = [] := by
  decide +kernel

end NativeRustcVmArm.Top.Verify
