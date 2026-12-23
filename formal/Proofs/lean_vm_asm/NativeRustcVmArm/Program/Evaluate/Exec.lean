module

public import NativeRustcVmArm.Whir.MathFrame
public import Bridge.NativeRustcVmArm.Code.Vm.ProgramEvaluate
public meta import Bridge.NativeRustcVmArm.Code.Vm.ProgramEvaluate
public meta import NativeRustcVmArm.Whir.Common
public meta import NativeRustcVmArm.Whir.MathFrame

/-!
# `evaluate`'s blocks, run by the symbolic executor (AArch64)

The frame holds the output address at SP + 8, cursor at +16, selector weight at +24,
product at +48, block result at +72 and its payload copy at +104. Saved registers start at +128.
- `entryS` (region 0 the frame below SP): `b0`;
- `e1S` (region 0 the frame, region 1 the words' word `4`, X1 32 bytes below it): `b1`;
- `oS` (region 0 the frame, region 1 `out`, X0): `b2`, `b12`;
- `frS` (region 0 the frame from SP): `b3` to `b7`, `b9`, `b10`, `b14`;
- `mulS` (X29 points 72 bytes into the frame): `b8`;
- `outS` (region 0 the frame, region 1 `out`, its address at SP + 8): `b11`, `b13`.
-/

namespace NativeRustcVmArm.Program.Evaluate

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.ProgramEvaluate
open NativeRustcVmArm.Whir (keepsRegs freeRegs after restores)

@[expose] public section

def entryS : SState := init [(224, true)] (.ptr 0 224)
def e1S : SState := init [(224, true), (8, false)] (.ptr 0 0) [(.X1, .ptr 1 (-32))]
def oS : SState := init [(224, true), (32, false)] (.ptr 0 0) [(.X0, .ptr 1 0)]
def frS : SState := init [(224, true)] (.ptr 0 0)
def mulS : SState := init [(224, true)] (.ptr 0 0) [(.X29, .ptr 0 72)]
def outS : SState := init [(224, true), (32, false)] (.ptr 0 0) [] [] [] [(.load 0 8 8, 1, 0)]

/-- The prologue's slots. -/
def slots : List (Nat × XReg) :=
  [(128, .X29), (136, .X30), (144, .X28), (152, .X27), (160, .X26), (168, .X25),
    (176, .X24), (184, .X23), (192, .X22), (200, .X21), (208, .X20), (216, .X19)]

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
sym_block run_b8 := exec b8 mulS
sym_block run_b9 := exec b9 frS
sym_block run_b10 := exec b10 frS
sym_block run_b11 := exec b11 outS
sym_block run_b13 := exec b13 outS
sym_block run_b14 := exec b14 frS

/-- The prologue: the slots written, the frame's writes below `224`, the other callee-saved
registers kept. -/
public theorem f_b0 : (∀ p ∈ slots, p.1 + 8 ≤ 224 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 224) ∧
    (∀ r ∈ freeRegs slots, (after b0 entryS).reg r = some (.reg r)) := by
  native_decide

/-- `b1` reads; `b2` spills `out`'s address at `8`; `b12` stores `None`. -/
public theorem f_b12 :
    keepsRegs e1S (after b1 e1S) (freeRegs slots) = true ∧ (after b1 e1S).mem = [] ∧
    keepsRegs oS (after b2 oS) (freeRegs slots) = true ∧
    (∀ w ∈ (after b2 oS).mem, w.r = 0 ∧ w.off + w.n ≤ 16) ∧
    (∀ i < 8, findWrite 0 (8 + i) (after b2 oS).mem = some (.ptr 1 0, i)) ∧
    keepsRegs oS (after b12 oS) (freeRegs slots) = true ∧
    (∀ w ∈ (after b12 oS).mem, w.r = 1 ∧ w.off + w.n ≤ 8) ∧
    (∀ i < 8, findWrite 1 i (after b12 oS).mem = some (.lit 0, i)) := by
  native_decide

/-- The frame's blocks keep the slots' registers and SP. -/
public theorem f_keeps :
    keepsRegs frS (after b3 frS) (freeRegs slots) = true ∧ (after b3 frS).mem = [] ∧
    keepsRegs frS (after b4 frS) (freeRegs slots) = true ∧
    (∀ w ∈ (after b4 frS).mem, w.r = 0 ∧ 16 ≤ w.off ∧ w.off + w.n ≤ 24) ∧
    (∀ i < 8, findWrite 0 (16 + i) (after b4 frS).mem = some (.lit 5, i)) ∧
    keepsRegs frS (after b5 frS) (freeRegs slots) = true ∧ (after b5 frS).mem = [] ∧
    keepsRegs frS (after b6 frS) (freeRegs slots) = true ∧ (after b6 frS).mem = [] ∧
    keepsRegs frS (after b7 frS) (freeRegs slots) = true ∧ (after b7 frS).mem = [] ∧
    keepsRegs mulS (after b8 mulS) (freeRegs slots) = true ∧
    (∀ w ∈ (after b8 mulS).mem, w.r = 0 ∧ 104 ≤ w.off ∧ w.off + w.n ≤ 128) ∧
    keepsRegs frS (after b9 frS) (freeRegs slots) = true ∧ (after b9 frS).mem = [] ∧
    keepsRegs frS (after b10 frS) (freeRegs slots) = true ∧ (after b10 frS).mem = [] := by
  native_decide

/-- `b11` and `b13`'s stores into `out`. -/
public theorem f_out :
    keepsRegs outS (after b11 outS) (freeRegs slots) = true ∧
    (∀ w ∈ (after b11 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 32) ∧
    (∀ i < 8, findWrite 1 i (after b11 outS).mem = some (.lit 1, i) ∧
      findWrite 1 (8 + i) (after b11 outS).mem = some (.reg .X27, i) ∧
      findWrite 1 (16 + i) (after b11 outS).mem = some (.reg .X28, i) ∧
      findWrite 1 (24 + i) (after b11 outS).mem = some (.reg .X26, i)) ∧
    keepsRegs outS (after b13 outS) (freeRegs slots) = true ∧
    (∀ w ∈ (after b13 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 8) ∧
    (∀ i < 8, findWrite 1 i (after b13 outS).mem = some (.lit 0, i)) := by
  native_decide

public theorem f_b14 : restores slots 224 (after b14 frS) = true ∧ (after b14 frS).mem = [] := by
  native_decide

end NativeRustcVmArm.Program.Evaluate
