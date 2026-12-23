module

public import NativeRustcVmArm.Top.Frame
public import Bridge.NativeRustcVmArm.Code.Vm.Seed
public meta import Bridge.NativeRustcVmArm.Code.Vm.Seed
public meta import NativeRustcVmArm.Top.Frame

/-!
# `seed`'s blocks, run by the symbolic executor

`seed` (`sub sp, sp, #240`; the state at the frame's byte 8): the states its proof starts blocks
from and the executor's results (`run_*`):
- `entryS`, at the entry (`b0`: the prologue, the IV copied to the frame's bytes 8 to 39, ending in
  `bl memset`): region 0 the 240-byte frame below SP, region 1 the IV (X1);
- `pubS`, after `memset` (`b1`: the public input copied to the frame's bytes 40 to 71, ending in
  `bl keccak_f`): region 0 the frame (SP), region 1 the public input (X19);
- `noneS`, after `keccak_f` (`b2`, ending in `bl memcpy`): no region;
- `exitS`, after `memcpy` (`b3`, the epilogue): region 0 the frame (SP).
-/

namespace NativeRustcVmArm.Top.Seed

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Seed

@[expose] public section

/-- At the entry: the frame (region 0) and the IV (region 1, X1). -/
def entryS : SState := init [(240, true), (32, false)] (.ptr 0 240) [(.X1, .ptr 1 0)]

/-- No region. -/
def noneS : SState := init []

/-- After `memset`: the frame (region 0) and the public input (region 1, X19). -/
def pubS : SState := init [(240, true), (32, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

/-- After `memcpy`: the frame (region 0). -/
def exitS : SState := init [(240, true)] (.ptr 0 0)

/-- The prologue's slots in the frame. -/
def slots : List (Nat × XReg) := [(208, .X30), (224, .X20), (232, .X19)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 pubS
sym_block run_b2 := exec b2 noneS
sym_block run_b3 := exec b3 exitS

public theorem b0_slots : ∀ p ∈ slots, ∀ i < 8,
    findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i) := by
  native_decide

public theorem b0_mem : ∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 240 := by
  native_decide

public theorem b0_words : ∀ q < 4, ∀ i < 8, findWrite 0 ((8 + 8 * q) + i) (after b0 entryS).mem =
    some (.load 1 (8 * q) 8, i) := by
  native_decide

public theorem b0_regs : ∀ r ∈ [XReg.X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
    (after b0 entryS).reg r = some (.reg r) := by
  native_decide

public theorem b0_args : (after b0 entryS).reg .X0 = some (.ptr 0 72) ∧
    (after b0 entryS).reg .X1 = some (.lit 0) ∧ (after b0 entryS).reg .X2 = some (.lit 136) ∧
    (after b0 entryS).reg .X19 = some (.reg .X2) ∧ (after b0 entryS).reg .X20 = some (.reg .X0) := by
  native_decide

public theorem b1_words : ∀ q < 4, ∀ i < 8, findWrite 0 ((40 + 8 * q) + i) (after b1 pubS).mem =
    some (.load 1 (8 * q) 8, i) := by
  native_decide

public theorem b1_keeps : keepsRegs pubS (after b1 pubS) calleeRegs = true := by
  native_decide

public theorem b1_mem1 : ∀ w ∈ (after b1 pubS).mem, w.r = 0 ∧ 40 ≤ w.off ∧ w.off + w.n ≤ 72 := by
  native_decide

public theorem b2_keeps : keepsRegs noneS (after b2 noneS) calleeRegs = true ∧
    (after b2 noneS).mem = [] := by
  native_decide

public theorem b3_restores : restores slots 240 (after b3 exitS) = true := by
  native_decide

public theorem b3_mem : (after b3 exitS).mem = [] := by native_decide

end NativeRustcVmArm.Top.Seed
