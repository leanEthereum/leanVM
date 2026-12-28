module

public import NativeRustcVmArm.Arrays.Common
public meta import NativeRustcVmArm.Arrays.Common
public import Bridge.NativeRustcVmArm.Code.Vm.ScaledMul
public meta import Bridge.NativeRustcVmArm.Code.Vm.ScaledMul

/-! Symbolic blocks of `Scaled::mul`: load the argument, accumulate a window, store the result. -/

namespace NativeRustcVmArm.Field.ScaledMul

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.ScaledMul NativeRustcVmArm.Arrays

set_option Elab.async false

@[expose] public section

abbrev entryS : SState := init [(24, false)] .sp [(.X2, .ptr 0 0)]

/-- The window read from one argument limb. -/
def idx (r : XReg) : Sym := .bin .and .W64 (.bin .lsrv .W64 (.reg r) (.reg .X8)) (.lit 63)

/-- The `umaddl` computes the entry displacement from the current first-limb table. -/
def indexed (r : XReg) : Sym := .bin .add .W64
  (.bin .mul .W64 (.un .trunc .W32 (idx r)) (.lit 24)) (.reg .X1)

/-- The three regions are the three individual entries selected by this iteration. -/
def loopS : SState := init [(24, false), (24, false), (24, false)] .sp
  [(.X12, .lit 24), (.X13, .lit 16896)] [] []
  [(indexed .X10, 0, 0), (indexed .X11, 1, -16896), (indexed .X9, 2, -33792)]

abbrev storeS : SState := init [(24, false)] .sp [(.X0, .ptr 0 0)]

/-- The next window's bit shift. -/
def nextShift : Sym := .bin .add .W64 (.reg .X8) (.lit 6)

abbrev more : SBool := .not (.cmp .eq .W64 nextShift (.lit 66))

/-- The three selected entries added to the accumulator, for a single output limb. -/
def accum (r : XReg) (off : Nat) : Sym :=
  .bin .eor .W64 (.bin .eor .W64 (.bin .eor .W64 (.load 0 off 8) (.reg r))
    (.load 1 off 8)) (.load 2 off 8)

end

sym_block run_entry := exec b0 entryS
sym_block run_loop := exec b1 loopS
sym_block run_store := exec b2 storeS

public theorem entry_run : exec b0 entryS = some (after b0 entryS, .fall) := by
  rw [after_eq run_entry, run_entry]

public theorem loop_run : exec b1 loopS = some (after b1 loopS, .cond more label_1) := by
  rw [after_eq run_loop, run_loop]
  rfl

public theorem store_run : exec b2 storeS = some (after b2 storeS, .ret) := by
  rw [after_eq run_store, run_store]

public theorem entry_facts :
    (after b0 entryS).mem = [] ∧ keeps entryS (after b0 entryS) = true ∧
    (after b0 entryS).reg .X0 = some (.reg .X0) ∧ (after b0 entryS).reg .X1 = some (.reg .X1) ∧
    (after b0 entryS).reg .X30 = some (.reg .X30) ∧
    (after b0 entryS).reg .X8 = some (.lit 0) ∧
    (after b0 entryS).reg .X10 = some (.load 0 0 8) ∧
    (after b0 entryS).reg .X11 = some (.load 0 8 8) ∧
    (after b0 entryS).reg .X9 = some (.load 0 16 8) ∧
    (after b0 entryS).reg .X12 = some (.lit 24) ∧ (after b0 entryS).reg .X13 = some (.lit 16896) ∧
    (after b0 entryS).reg .X14 = some (.lit 0) ∧ (after b0 entryS).reg .X15 = some (.lit 0) ∧
    (after b0 entryS).reg .X16 = some (.lit 0) := by decide +kernel

public theorem loop_facts :
    (after b1 loopS).mem = [] ∧ keeps loopS (after b1 loopS) = true ∧
    (after b1 loopS).reg .X0 = some (.reg .X0) ∧
    (after b1 loopS).reg .X1 = some (.bin .add .W64 (.reg .X1) (.lit 1536)) ∧
    (after b1 loopS).reg .X30 = some (.reg .X30) ∧
    (after b1 loopS).reg .X8 = some nextShift ∧
    (after b1 loopS).reg .X10 = some (.reg .X10) ∧ (after b1 loopS).reg .X11 = some (.reg .X11) ∧
    (after b1 loopS).reg .X9 = some (.reg .X9) ∧
    (after b1 loopS).reg .X12 = some (.lit 24) ∧ (after b1 loopS).reg .X13 = some (.lit 16896) ∧
    (after b1 loopS).reg .X14 = some (accum .X14 0) ∧
    (after b1 loopS).reg .X15 = some (accum .X15 8) ∧
    (after b1 loopS).reg .X16 = some (accum .X16 16) := by decide +kernel

public theorem store_facts :
    keeps storeS (after b2 storeS) = true ∧
    (after b2 storeS).reg .X30 = some (.reg .X30) ∧
    (∀ w ∈ (after b2 storeS).mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    (∀ i < 8, findWrite 0 i (after b2 storeS).mem = some (.reg .X14, i)) ∧
    (∀ i < 8, findWrite 0 (8 + i) (after b2 storeS).mem = some (.reg .X15, i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) (after b2 storeS).mem = some (.reg .X16, i)) := by decide +kernel

end NativeRustcVmArm.Field.ScaledMul
