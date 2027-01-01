module

public import NativeRustcVmArm.Layout.Common
public import NativeRustcVmArm.Arrays.Common
public import Bridge.NativeRustcVmArm.Code.Vm.ColumnKappas
public import NativeRustcVm.Layout.ColumnKappas
public meta import Bridge.NativeRustcVmArm.Code.Vm.ColumnKappas
public meta import NativeRustcVmArm.Layout.Common
public meta import NativeRustcVmArm.Arrays.Common

/-!
# `column_kappas`'s blocks, run by the symbolic executor

- `entryS`, at the entry: region 0 the 2128-byte frame (`b0`: the prologue, then `memset`);
- `fillS`, the first 71 columns (`b1`): region 0 the frame, region 1 the six heights (X20). Column
  `c`'s log-size is `colSym (srcOf c)`: the memory's log-size (X22), the bytecode's (X21),
  `q_keccak`'s (`heights[5] + 6`) or a table's height;
- `quadS`, a turn of the loop on the `KECCAK` table's columns, four at a time (`b2`): region 0 the
  four words, at byte `568` of X23 + X8;
- `frameS`, the last three columns with `memcpy`'s arguments, and the epilogue (`b3`, `b4`): region 0 the
  frame.
-/

namespace NativeRustcVmArm.Layout.ColumnKappas

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.ColumnKappas
open NativeRustcVmArm.Arrays (calleeRegs inSlots keepsAll restores)
open NativeRustcVm.Layout (kappasBytes srcOf)

@[expose] public section

/-- At the entry: the frame, SP its top. -/
def entryS : SState := init [(2128, true)] (.ptr 0 2128)
/-- After `memset`: the frame, the heights at X20. -/
def fillS : SState := init [(2128, true), (48, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]
/-- A turn of the loop: the four words from byte `568` of X23 + X8. -/
def quadS : SState :=
  init [(32, false)] .sp [] [] [] [(.bin .add .W64 (.reg .X23) (.reg .X8), 0, -568)]
/-- The frame. -/
def frameS : SState := init [(2128, true)] (.ptr 0 0)

/-- The prologue's slots in the frame. -/
def slots : List (Nat × XReg) :=
  [(2064, .X29), (2080, .X30), (2088, .X23), (2096, .X22), (2104, .X21), (2112, .X20), (2120, .X19)]

/-- The callee-saved registers outside the slots. -/
abbrev keptRegs : List XReg := calleeRegs.filter fun r ↦ !inSlots slots r

/-- The symbolic value of a source. -/
def colSym : Nat → Sym
  | 0 => .reg .X22
  | 1 => .reg .X21
  | 2 => .bin .add .W64 (.load 1 40 8) (.lit 6)
  | s => .load 1 (8 * (s - 3)) 8

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 fillS
sym_block run_b2 := exec b2 quadS
sym_block run_b3 := exec b3 frameS
sym_block run_b4 := exec b4 frameS

public theorem b0_frame : (after b0 entryS).sp = .ptr 0 0 ∧
    (∀ p ∈ slots, p.1 + 8 ≤ 2128 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 2128) ∧
    (∀ r ∈ calleeRegs, inSlots slots r = false → (after b0 entryS).reg r = some (.reg r)) := by
  decide +kernel

public theorem b1_facts : keepsAll fillS { after b1 fillS with mem := [] } keptRegs = true ∧
    (∀ w ∈ (after b1 fillS).mem, w.r = 0 ∧ w.off + w.n ≤ lit% kappasBytes) ∧
    ∀ c < 71, ∀ i < 8, findWrite 0 (8 * c + i) (after b1 fillS).mem =
      some (colSym (srcOf c), i) := by
  decide +kernel

public theorem b2_facts : keepsAll quadS { after b2 quadS with mem := [] } keptRegs = true ∧
    (∀ w ∈ (after b2 quadS).mem, w.r = 0 ∧ w.off + w.n ≤ 32) ∧
    ∀ j < 4, ∀ i < 8, findWrite 0 (8 * j + i) (after b2 quadS).mem = some (.reg .X10, i) := by
  decide +kernel

public theorem b3_facts : keepsAll frameS { after b3 frameS with mem := [] } keptRegs = true ∧
    (∀ w ∈ (after b3 frameS).mem, w.r = 0 ∧ 2040 ≤ w.off ∧ w.off + w.n ≤ lit% kappasBytes) ∧
    ∀ j < 3, ∀ i < 8, findWrite 0 (2040 + 8 * j + i) (after b3 frameS).mem = some (.reg .X10, i) := by
  decide +kernel

public theorem b4_restores : restores slots 2128 (after b4 frameS) = true ∧
    (after b4 frameS).mem = [] := by decide +kernel

end NativeRustcVmArm.Layout.ColumnKappas
