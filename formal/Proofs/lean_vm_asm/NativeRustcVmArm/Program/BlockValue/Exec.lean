module

public import NativeRustcVmArm.Whir.MathFrame
public import Bridge.NativeRustcVmArm.Code.Vm.ProgramBlockValue
public meta import Bridge.NativeRustcVmArm.Code.Vm.ProgramBlockValue
public meta import NativeRustcVmArm.Whir.Common
public meta import NativeRustcVmArm.Whir.MathFrame

/-!
# `block_value`'s blocks, run by the symbolic executor (AArch64)

The frame holds the first `kmul` result at SP, the arguments at SP + 8 to SP + 40,
then the saved registers from SP + 48. A word read at `words + 8·i` or a low weight
read at `low + 24·i` is aliased to a region of its own.
- `curS` (region 0 the cursor, X3): `b0`; `outS` (region 0 `out`, X0): `b19`, `b22`;
- `proS` (region 0 the frame below SP, region 1 the cursor, region 2 the word at X8): `b1`;
- `rdS i` (region 0 the cursor, region 1 the word at `i`): `b4`, `b5`, `b8`;
- `lowS` (region 0 `low`'s element at X13): `b10`;
- `frS` (region 0 the frame from SP): `b14` to `b17`;
- `exitS` (region 0 the frame, region 1 `out`): `b23`;
- `regsS` (no region): the others.
-/

namespace NativeRustcVmArm.Program.BlockValue

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.ProgramBlockValue
open NativeRustcVmArm.Whir (keepsRegs freeRegs after restores)

@[expose] public section

/-- The word at the index register `i`. -/
def wIdx (i : XReg) : Sym := .bin .add .W64 (.reg .X1) (.un (.memExtend ⟨.UXTX, .E3⟩) .W64 (.reg i))
/-- `low`'s element at X13. -/
def lIdx : Sym := .bin .add .W64 (.bin .mul .W64 (.un .trunc .W32 (.reg .X13))
  (.un .trunc .W32 (.reg .X29))) (.reg .X4)

def regsS : SState := init [] .sp
def curS : SState := init [(8, false)] .sp [(.X3, .ptr 0 0)]
def outS : SState := init [(32, false)] .sp [(.X0, .ptr 0 0)]
def proS : SState :=
  init [(144, true), (8, false), (8, false)] (.ptr 0 144) [(.X3, .ptr 1 0)] [] [] [(wIdx .X8, 2, 0)]
def rdS (i : XReg) : SState := init [(8, false), (8, false)] .sp [(.X3, .ptr 0 0)] [] [] [(wIdx i, 1, 0)]
def lowS : SState := init [(24, false)] .sp [] [] [] [(lIdx, 0, 0)]
def frS : SState := init [(144, true)] (.ptr 0 0)
def exitS : SState := init [(144, true), (32, false)] (.ptr 0 0) [(.X0, .ptr 1 0)]

/-- The prologue's slots. -/
def slots : List (Nat × XReg) :=
  [(48, .X29), (56, .X30), (64, .X28), (72, .X27), (80, .X26), (88, .X25), (96, .X24),
    (104, .X23), (112, .X22), (120, .X21), (128, .X20), (136, .X19)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 curS
sym_block run_b1 := exec b1 proS
sym_block run_b2 := exec b2 regsS
sym_block run_b3 := exec b3 regsS
sym_block run_b4 := exec b4 (rdS .X27)
sym_block run_b5 := exec b5 (rdS .X8)
sym_block run_b6 := exec b6 regsS
sym_block run_b7 := exec b7 regsS
sym_block run_b8 := exec b8 (rdS .X27)
sym_block run_b9 := exec b9 regsS
sym_block run_b10 := exec b10 lowS
sym_block run_b11 := exec b11 regsS
sym_block run_b12 := exec b12 regsS
sym_block run_b13 := exec b13 regsS
sym_block run_b14 := exec b14 frS
sym_block run_b15 := exec b15 frS
sym_block run_b16 := exec b16 frS
sym_block run_b17 := exec b17 frS
sym_block run_b18 := exec b18 regsS
sym_block run_b19 := exec b19 outS
sym_block run_b20 := exec b20 regsS
sym_block run_b21 := exec b21 regsS
sym_block run_b22 := exec b22 outS
sym_block run_b23 := exec b23 exitS

public theorem b1_frame : (∀ p ∈ slots, p.1 + 8 ≤ 144 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b1 proS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b1 proS).mem, (w.r = 0 ∧ 48 ≤ w.off ∧ w.off + w.n ≤ 144) ∨
      (w.r = 1 ∧ w.off + w.n ≤ 8)) ∧
    (∀ r ∈ freeRegs slots, (after b1 proS).reg r = some (.reg r)) ∧
    (after b1 proS).sp = .ptr 0 0 := by
  native_decide
public theorem b2_keeps : keepsRegs regsS (after b2 regsS) (freeRegs slots) = true ∧
    (after b2 regsS).mem = [] := by native_decide
public theorem b3_keeps : keepsRegs regsS (after b3 regsS) (freeRegs slots) = true ∧
    (after b3 regsS).mem = [] := by native_decide
public theorem b6_keeps : keepsRegs regsS (after b6 regsS) (freeRegs slots) = true ∧
    (after b6 regsS).mem = [] := by native_decide
public theorem b7_keeps : keepsRegs regsS (after b7 regsS) (freeRegs slots) = true ∧
    (after b7 regsS).mem = [] := by native_decide
public theorem b9_keeps : keepsRegs regsS (after b9 regsS) (freeRegs slots) = true ∧
    (after b9 regsS).mem = [] := by native_decide
public theorem b11_keeps : keepsRegs regsS (after b11 regsS) (freeRegs slots) = true ∧
    (after b11 regsS).mem = [] := by native_decide
public theorem b12_keeps : keepsRegs regsS (after b12 regsS) (freeRegs slots) = true ∧
    (after b12 regsS).mem = [] := by native_decide
public theorem b13_keeps : keepsRegs regsS (after b13 regsS) (freeRegs slots) = true ∧
    (after b13 regsS).mem = [] := by native_decide
public theorem b18_keeps : keepsRegs regsS (after b18 regsS) (freeRegs slots) = true ∧
    (after b18 regsS).mem = [] := by native_decide
public theorem b20_keeps : keepsRegs regsS (after b20 regsS) (freeRegs slots) = true ∧
    (after b20 regsS).mem = [] := by native_decide
public theorem b21_keeps : keepsRegs regsS (after b21 regsS) (freeRegs slots) = true ∧
    (after b21 regsS).mem = [] := by native_decide
public theorem b4_keeps : keepsRegs (rdS .X27) (after b4 (rdS .X27)) (freeRegs slots) = true ∧
    ∀ w ∈ (after b4 (rdS .X27)).mem, w.r = 0 ∧ w.off + w.n ≤ 8 := by native_decide
public theorem b5_keeps : keepsRegs (rdS .X8) (after b5 (rdS .X8)) (freeRegs slots) = true ∧
    ∀ w ∈ (after b5 (rdS .X8)).mem, w.r = 0 ∧ w.off + w.n ≤ 8 := by native_decide
public theorem b8_keeps : keepsRegs (rdS .X27) (after b8 (rdS .X27)) (freeRegs slots) = true ∧
    ∀ w ∈ (after b8 (rdS .X27)).mem, w.r = 0 ∧ w.off + w.n ≤ 8 := by native_decide
public theorem b10_keeps : keepsRegs lowS (after b10 lowS) (freeRegs slots) = true ∧
    (after b10 lowS).mem = [] := by native_decide
public theorem b14_keeps : keepsRegs frS (after b14 frS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b14 frS).mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 48 := by native_decide
public theorem b15_keeps : keepsRegs frS (after b15 frS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b15 frS).mem, w.r = 0 ∧ w.off + w.n ≤ 8 := by native_decide
public theorem b16_keeps : keepsRegs frS (after b16 frS) (freeRegs slots) = true ∧
    (after b16 frS).mem = [] := by native_decide
public theorem b17_keeps : keepsRegs frS (after b17 frS) (freeRegs slots) = true ∧
    (after b17 frS).mem = [] := by native_decide
public theorem b22_keeps : keepsRegs outS (after b22 outS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b22 outS).mem, w.r = 0 ∧ w.off + w.n ≤ 32 := by native_decide
public theorem b23_restores : restores slots 144 (after b23 exitS) = true ∧
    ∀ w ∈ (after b23 exitS).mem, w.r = 1 ∧ w.off + w.n ≤ 8 := by native_decide

end NativeRustcVmArm.Program.BlockValue
