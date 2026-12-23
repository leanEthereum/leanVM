module

public import NativeRustcVmArm.Top.Frame
public import Bridge.NativeRustcVmArm.Code.Vm.Verify
public meta import Bridge.NativeRustcVmArm.Code.Vm.Verify
public meta import NativeRustcVmArm.Top.Frame

/-!
# `verify`'s blocks, run by the symbolic executor

`verify` saves nine registers in the last 80 bytes of its 1072-byte frame. `b0` writes the
program's IV at SP + 736 and calls `seed` on a temporary at SP + 768. `b1` pads the temporary
with zeros and copies it to the transcript at SP + 8. `b2` zeros the rest of the sponge with
`memset`. `b3` installs the proof slice and initializes the roots, then calls `verify_execution`.
`b4` tests whether any proof bytes remain and returns.
-/

namespace NativeRustcVmArm.Top.Verify

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Verify

@[expose] public section

/-- At the entry: the frame (region 0) and the program's first four words (region 1, X0). -/
def entryS : SState := init [(1072, true), (32, false)] (.ptr 0 1072) [(.X0, .ptr 1 0)]

/-- The frame after any of the calls. -/
def bodyS : SState := init [(1072, true)] (.ptr 0 0)

/-- After the copy, X25 addresses the transcript at SP + 8. -/
def copiedS : SState := init [(1072, true)] (.ptr 0 0) [(.X25, .ptr 0 8)]

/-- The prologue's slots in the frame. -/
def slots : List (Nat × XReg) :=
  [(992, .X29), (1008, .X30), (1016, .X25), (1024, .X24), (1032, .X23), (1040, .X22),
    (1048, .X21), (1056, .X20), (1064, .X19)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 bodyS
sym_block run_b2 := exec b2 copiedS
sym_block run_b3 := exec b3 bodyS
sym_block run_b4 := exec b4 bodyS

public theorem b0_slots : ∀ p ∈ slots, ∀ i < 8,
    findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i) := by
  native_decide

public theorem b0_mem : ∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ 736 ≤ w.off ∧ w.off + w.n ≤ 1072 := by
  native_decide

public theorem b0_words : ∀ q < 4, ∀ i < 8, findWrite 0 ((736 + 8 * q) + i) (after b0 entryS).mem =
    some (.load 1 (8 * q) 8, i) := by
  native_decide

public theorem b0_regs : ∀ r ∈ [XReg.X26, .X27, .X28],
    (after b0 entryS).reg r = some (.reg r) := by
  native_decide

public theorem b0_args : (after b0 entryS).reg .X0 = some (.ptr 0 768) ∧
    (after b0 entryS).reg .X1 = some (.ptr 0 736) ∧ (after b0 entryS).reg .X2 = some (.reg .X2) ∧
    (after b0 entryS).reg .X19 = some (.reg .X5) ∧ (after b0 entryS).reg .X20 = some (.reg .X2) ∧
    (after b0 entryS).reg .X21 = some (.ptr 1 0) ∧ (after b0 entryS).reg .X22 = some (.reg .X1) ∧
    (after b0 entryS).reg .X23 = some (.reg .X4) ∧ (after b0 entryS).reg .X24 = some (.reg .X3) := by
  native_decide

public theorem b1_keeps :
    keepsRegs bodyS (after b1 bodyS) (calleeRegs.filter (· != .X25)) = true := by native_decide

public theorem b1_mem : ∀ w ∈ (after b1 bodyS).mem, w.r = 0 ∧ 968 ≤ w.off ∧ w.off + w.n ≤ 992 := by
  native_decide

public theorem b2_keeps : keepsRegs copiedS (after b2 copiedS) calleeRegs = true := by native_decide

public theorem b2_mem : ∀ w ∈ (after b2 copiedS).mem, w.r = 0 ∧ 232 ≤ w.off ∧ w.off + w.n ≤ 240 := by
  native_decide

public theorem b3_keeps : keepsRegs bodyS (after b3 bodyS) calleeRegs = true := by native_decide

public theorem b3_mem : ∀ w ∈ (after b3 bodyS).mem, w.r = 0 ∧ 376 ≤ w.off ∧ w.off + w.n ≤ 736 := by
  native_decide

public theorem b3_words :
    (∀ i < 8, findWrite 0 (728 + i) (after b3 bodyS).mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 0 (376 + i) (after b3 bodyS).mem = some (.reg .X24, i)) ∧
    (∀ i < 8, findWrite 0 (384 + i) (after b3 bodyS).mem = some (.reg .X23, i)) := by
  native_decide

public theorem b3_args : (after b3 bodyS).reg .X0 = some (.ptr 0 8) ∧
    (after b3 bodyS).reg .X1 = some (.reg .X21) ∧ (after b3 bodyS).reg .X2 = some (.reg .X22) ∧
    (after b3 bodyS).reg .X3 = some (.reg .X20) ∧ (after b3 bodyS).reg .X4 = some (.reg .X19) := by
  native_decide

public theorem b4_x0 : (after b4 bodyS).reg .X0 = some (.ite
    (SBool.cmp .eq .W64 (.load 0 384 8) (.lit 0)).not (.lit 0) (.un .trunc .W32 (.reg .X0))) := by
  native_decide

public theorem b4_restores : restores slots 1072 (after b4 bodyS) = true ∧
    (after b4 bodyS).mem = [] := by
  native_decide

end NativeRustcVmArm.Top.Verify
