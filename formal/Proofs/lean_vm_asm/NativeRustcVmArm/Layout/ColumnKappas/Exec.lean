module

public import NativeRustcVmArm.Layout.Common
public import NativeRustcVmArm.Arrays.Common
public import Bridge.NativeRustcVmArm.Code.Vm.ColumnKappas
public meta import Bridge.NativeRustcVmArm.Code.Vm.ColumnKappas
public meta import NativeRustcVmArm.Layout.Common
public meta import NativeRustcVmArm.Arrays.Common

/-!
# `column_kappas`'s blocks, run by the symbolic executor

- `entryS`, at the entry: region 0 the 2160-byte frame (`b0`: the prologue, then `memset`);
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
open NativeRustcVm.Layout (kappasBytes)

@[expose] public section

/-- At the entry: the frame, SP its top. -/
def entryS : SState := init [(2160, true)] (.ptr 0 2160)
/-- After `memset`: the frame, the heights at X20. -/
def fillS : SState := init [(2160, true), (48, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]
/-- A turn of the loop: the four words from byte `568` of X23 + X8. -/
def quadS : SState :=
  init [(32, false)] .sp [] [] [] [(.bin .add .W64 (.reg .X23) (.reg .X8), 0, -568)]
/-- The frame. -/
def frameS : SState := init [(2160, true)] (.ptr 0 0)

/-- The prologue's slots in the frame. -/
def slots : List (Nat × XReg) :=
  [(2096, .X29), (2112, .X30), (2120, .X23), (2128, .X22), (2136, .X21), (2144, .X20), (2152, .X19)]

/-- The callee-saved registers outside the slots. -/
abbrev keptRegs : List XReg := calleeRegs.filter fun r ↦ !inSlots slots r

/-- Where column `c`'s log-size comes from: `0` the memory's, `1` the bytecode's, `2`
`q_keccak`'s, `3 + t` table `t`'s height. -/
def srcOf (c : Nat) : Nat :=
  if c < 4 then 0 else if c = 4 then 1 else if c = 5 then 2 else if c < 21 then 3
  else if c < 36 then 4 else if c < 44 then 5 else if c < 57 then 6 else if c < 71 then 7 else 8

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
    (∀ p ∈ slots, p.1 + 8 ≤ 2160 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 2160) ∧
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
    (∀ w ∈ (after b3 frameS).mem, w.r = 0 ∧ 2072 ≤ w.off ∧ w.off + w.n ≤ lit% kappasBytes) ∧
    ∀ j < 3, ∀ i < 8, findWrite 0 (2072 + 8 * j + i) (after b3 frameS).mem = some (.reg .X10, i) := by
  decide +kernel

public theorem b4_restores : restores slots 2160 (after b4 frameS) = true ∧
    (after b4 frameS).mem = [] := by decide +kernel

end NativeRustcVmArm.Layout.ColumnKappas
