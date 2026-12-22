module

public import NativeRustcVmArm.Top.Frame
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyExecution
public meta import Bridge.NativeRustcVmArm.Code.Vm.VerifyExecution
public meta import NativeRustcVmArm.Top.Frame

/-!
# `verify_execution`'s blocks, run by the symbolic executor

The 144-byte frame holds saved registers from byte 48 on, the stacked-opening argument at
SP, and the program evaluation's result at SP + 16. `entryS` describes the frame and the program
header read by the prologue. `callS` describes the frame (SP) and the working area's first 80
bytes (X21), which supply the stack dimensions and Keccak log-height. `frameS` describes the
frame at the epilogue.
-/

namespace NativeRustcVmArm.Top.VerifyExecution

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyExecution

@[expose] public section

/-- At the entry: the frame (region 0) and the program header (region 1, X1). -/
def entryS : SState := init [(144, true), (40, false)] (.ptr 0 144) [(.X1, .ptr 1 0)]

/-- Between the calls: the frame (region 0, SP) and the work header (region 1, X21). -/
def callS : SState := init [(144, true), (80, false)] (.ptr 0 0) [(.X21, .ptr 1 0)]

/-- The frame (region 0, SP). -/
def frameS : SState := init [(144, true)] (.ptr 0 0)

/-- The prologue's slots in the frame. -/
def slots : List (Nat × XReg) :=
  [(48, .X30), (64, .X28), (72, .X27), (80, .X26), (88, .X25), (96, .X24), (104, .X23),
    (112, .X22), (120, .X21), (128, .X20), (136, .X19)]

/-- The callee-saved registers outside the slots. -/
def nonslots : List XReg := [.X29]

/-- The registers kept between calls: the program pointer and length, the work pointer, and the
callee-saved registers outside the slots. -/
def kept : List XReg := [.X19, .X20, .X21, .X29]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 callS
sym_block run_b2 := exec b2 callS
sym_block run_b3 := exec b3 callS
sym_block run_b4 := exec b4 callS
sym_block run_b5 := exec b5 callS
sym_block run_b6 := exec b6 callS
sym_block run_b7 := exec b7 callS
sym_block run_b8 := exec b8 callS
sym_block run_b9 := exec b9 callS
sym_block run_b10 := exec b10 callS
sym_block run_b11 := exec b11 callS
sym_block run_b12 := exec b12 callS
sym_block run_b13 := exec b13 callS
sym_block run_b14 := exec b14 callS
sym_block run_b15 := exec b15 callS
sym_block run_b16 := exec b16 callS
sym_block run_b17 := exec b17 callS
sym_block run_b18 := exec b18 callS
sym_block run_b24 := exec b24 callS
sym_block run_b25 := exec b25 frameS

public theorem b0_slots : ∀ p ∈ slots, ∀ i < 8,
    findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i) := by
  native_decide

public theorem b0_mem : ∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ 48 ≤ w.off ∧ w.off + w.n ≤ 144 := by
  native_decide

public theorem b0_regs : ∀ r ∈ nonslots, (after b0 entryS).reg r = some (.reg r) := by
  native_decide

/-- The blocks between the calls write nothing and keep SP and the registers outside the slots. -/
public theorem call_keeps : ∀ ds ∈ [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
    b15, b16, b18, b24], keepsRegs callS (after ds callS) kept = true ∧
      (after ds callS).mem = [] := by
  native_decide

/-- The branches after the calls change no register and write nothing. -/
public theorem branch_keeps : ∀ ds ∈ [b1, b3, b5, b7, b9, b11, b13, b15, b18],
    (after ds callS).regs = callS.regs ∧ (after ds callS).sp = callS.sp ∧
      (after ds callS).mem = [] := by
  native_decide

/-- `b17` writes the stack argument, the frame's first word. -/
public theorem b17_keeps : keepsRegs callS (after b17 callS) kept = true ∧
    ∀ w ∈ (after b17 callS).mem, w.r = 0 ∧ w.off + w.n ≤ 8 := by
  native_decide

public theorem b17_arg : ∀ i < 8,
    findWrite 0 i (after b17 callS).mem = some (.ptr 1 336136, i) := by
  native_decide

public theorem b25_restores : restores slots 144 (after b25 frameS) = true ∧
    (after b25 frameS).mem = [] := by
  native_decide

end NativeRustcVmArm.Top.VerifyExecution
