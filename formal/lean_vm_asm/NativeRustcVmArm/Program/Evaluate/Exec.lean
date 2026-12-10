module

public import NativeRustcVmArm.Whir.MathFrame
public import NativeRustcVmArm.Code.Vm.ProgramEvaluate
public meta import NativeRustcVmArm.Code.Vm.ProgramEvaluate
public meta import NativeRustcVmArm.Whir.Common

/-!
# `evaluate`'s blocks, run by the symbolic executor (AArch64)

The frame is 144 bytes below the entry's SP: `out`'s address at SP + 8, the cursor at SP + 16,
`block_value`'s result at SP + 24, the saved registers from SP + 48.
- `entryS` (region 0 the frame below SP): `b0`;
- `e1S` (region 0 the frame, region 1 the words' word `4`, X1 32 bytes below it): `b1`;
- `oS` (region 0 the frame, region 1 `out`, X0): `b2`, `b12`;
- `frS` (region 0 the frame from SP): `b3` to `b10`, `b14`;
- `outS` (region 0 the frame, region 1 `out`, its address at SP + 8): `b11`, `b13`.
-/

namespace NativeRustcVmArm.Program.Evaluate

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.ProgramEvaluate
open NativeRustcVmArm.Whir (keepsRegs freeRegs after restores)

@[expose] public section

def entryS : SState := init [(144, true)] (.ptr 0 144)
def e1S : SState := init [(144, true), (8, false)] (.ptr 0 0) [(.X1, .ptr 1 (-32))]
def oS : SState := init [(144, true), (24, false)] (.ptr 0 0) [(.X0, .ptr 1 0)]
def frS : SState := init [(144, true)] (.ptr 0 0)
def outS : SState := init [(144, true), (24, false)] (.ptr 0 0) [] [] [] [(.load 0 8 8, 1, 0)]

/-- The prologue's slots. -/
def slots : List (Nat × XReg) :=
  [(48, .X29), (56, .X30), (64, .X28), (72, .X27), (80, .X26), (88, .X25), (96, .X24),
    (104, .X23), (112, .X22), (120, .X21), (128, .X20), (136, .X19)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 e1S
sym_block run_b2 := exec b2 oS
sym_block run_b12 := exec b12 oS
sym_block run_b3 := exec b3 frS
sym_block run_b4 := exec b4 frS
sym_block run_b5 := exec b5 frS
sym_block run_b6 := exec b6 frS
sym_block run_b7 := exec b7 frS
sym_block run_b8 := exec b8 frS
sym_block run_b9 := exec b9 frS
sym_block run_b10 := exec b10 frS
sym_block run_b11 := exec b11 outS
sym_block run_b13 := exec b13 outS
sym_block run_b14 := exec b14 frS

/-- The prologue: the slots written, the frame's writes below `144`, the other callee-saved
registers kept. -/
public theorem f_b0 : (∀ p ∈ slots, p.1 + 8 ≤ 144 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 144) ∧
    (∀ r ∈ freeRegs slots, (after b0 entryS).reg r = some (.reg r)) := by
  decide +kernel

/-- `b1` reads; `b2` spills `out`'s address at `8`; `b12` stores `None`. -/
public theorem f_b12 :
    keepsRegs e1S (after b1 e1S) (freeRegs slots) = true ∧ (after b1 e1S).mem = [] ∧
    keepsRegs oS (after b2 oS) (freeRegs slots) = true ∧
    (∀ w ∈ (after b2 oS).mem, w.r = 0 ∧ w.off + w.n ≤ 16) ∧
    (∀ i < 8, findWrite 0 (8 + i) (after b2 oS).mem = some (.ptr 1 0, i)) ∧
    keepsRegs oS (after b12 oS) (freeRegs slots) = true ∧
    (∀ w ∈ (after b12 oS).mem, w.r = 1 ∧ w.off + w.n ≤ 8) ∧
    (∀ i < 8, findWrite 1 i (after b12 oS).mem = some (.lit 0, i)) := by
  decide +kernel

/-- The frame's blocks keep the slots' registers and SP. -/
public theorem f_keeps :
    keepsRegs frS (after b3 frS) (freeRegs slots) = true ∧ (after b3 frS).mem = [] ∧
    keepsRegs frS (after b4 frS) (freeRegs slots) = true ∧
    (∀ w ∈ (after b4 frS).mem, w.r = 0 ∧ 16 ≤ w.off ∧ w.off + w.n ≤ 24) ∧
    (∀ i < 8, findWrite 0 (16 + i) (after b4 frS).mem = some (.lit 5, i)) ∧
    keepsRegs frS (after b5 frS) (freeRegs slots) = true ∧ (after b5 frS).mem = [] ∧
    keepsRegs frS (after b6 frS) (freeRegs slots) = true ∧ (after b6 frS).mem = [] ∧
    keepsRegs frS (after b7 frS) (freeRegs slots) = true ∧ (after b7 frS).mem = [] ∧
    keepsRegs frS (after b8 frS) (freeRegs slots) = true ∧ (after b8 frS).mem = [] ∧
    keepsRegs frS (after b9 frS) (freeRegs slots) = true ∧ (after b9 frS).mem = [] ∧
    keepsRegs frS (after b10 frS) (freeRegs slots) = true ∧ (after b10 frS).mem = [] := by
  decide +kernel

/-- `b11` and `b13`'s stores into `out`. -/
public theorem f_out :
    keepsRegs outS (after b11 outS) (freeRegs slots) = true ∧
    (∀ w ∈ (after b11 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 24) ∧
    (∀ i < 8, findWrite 1 i (after b11 outS).mem = some (.lit 1, i) ∧
      findWrite 1 (8 + i) (after b11 outS).mem = some (.reg .X28, i) ∧
      findWrite 1 (16 + i) (after b11 outS).mem = some (.reg .X29, i)) ∧
    keepsRegs outS (after b13 outS) (freeRegs slots) = true ∧
    (∀ w ∈ (after b13 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 8) ∧
    (∀ i < 8, findWrite 1 i (after b13 outS).mem = some (.lit 0, i)) := by
  decide +kernel

public theorem f_b14 : restores slots 144 (after b14 frS) = true ∧ (after b14 frS).mem = [] := by
  decide +kernel

end NativeRustcVmArm.Program.Evaluate
