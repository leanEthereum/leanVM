module

public import NativeRustcVmArm.Top.Frame
public import NativeRustcVmArm.Code.Vm.VerifyExecution
public meta import NativeRustcVmArm.Code.Vm.VerifyExecution

/-!
# `verify_execution`'s blocks, run by the symbolic executor

The 128-byte frame holds saved registers from byte 32 on, the stacked-opening argument at
SP, and the program evaluation's result at SP + 8. `entryS` describes the frame and the program
header read by the prologue. `callS` describes the frame (SP) and the working area's first 80
bytes (X20), which supply the stack dimensions and Keccak log-height. `frameS` describes the
frame at the epilogue.
-/

namespace NativeRustcVmArm.Top.VerifyExecution

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyExecution

@[expose] public section

/-- At the entry: the frame (region 0) and the program header (region 1, X1). -/
def entryS : SState := init [(128, true), (40, false)] (.ptr 0 128) [(.X1, .ptr 1 0)]

/-- Between the calls: the frame (region 0, SP) and the work header (region 1, X20). -/
def callS : SState := init [(128, true), (80, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]

/-- The frame (region 0, SP). -/
def frameS : SState := init [(128, true)] (.ptr 0 0)

/-- The prologue's slots in the frame. -/
def slots : List (Nat × XReg) :=
  [(32, .X30), (48, .X28), (56, .X27), (64, .X26), (72, .X25), (80, .X24), (88, .X23),
    (96, .X22), (104, .X21), (112, .X20), (120, .X19)]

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
sym_block run_b19 := exec b19 callS
sym_block run_b23 := exec b23 callS
sym_block run_b24 := exec b24 frameS

public theorem b0_slots : ∀ p ∈ slots, ∀ i < 8,
    findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i) := by
  decide +kernel

public theorem b0_mem : ∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ 32 ≤ w.off ∧ w.off + w.n ≤ 128 := by
  decide +kernel

public theorem b0_regs : ∀ r ∈ nonslots, (after b0 entryS).reg r = some (.reg r) := by
  decide +kernel

/-- The blocks between the calls write nothing and keep SP and the registers outside the slots. -/
public theorem call_keeps : ∀ ds ∈ [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
    b15, b16, b17, b19, b23], keepsRegs callS (after ds callS) kept = true ∧
      (after ds callS).mem = [] := by
  decide +kernel

/-- The branches after the calls change no register and write nothing. -/
public theorem branch_keeps : ∀ ds ∈ [b1, b3, b5, b7, b9, b11, b13, b15, b17, b19],
    (after ds callS).regs = callS.regs ∧ (after ds callS).sp = callS.sp ∧
      (after ds callS).mem = [] := by
  decide +kernel

/-- `b18` writes the stack argument, the frame's first word. -/
public theorem b18_keeps : keepsRegs callS (after b18 callS) kept = true ∧
    ∀ w ∈ (after b18 callS).mem, w.r = 0 ∧ w.off + w.n ≤ 8 := by
  decide +kernel

public theorem b18_arg : ∀ i < 8,
    findWrite 0 i (after b18 callS).mem = some (.ptr 1 229504, i) := by
  decide +kernel

public theorem b24_restores : restores slots 128 (after b24 frameS) = true ∧
    (after b24 frameS).mem = [] := by
  decide +kernel

end NativeRustcVmArm.Top.VerifyExecution
