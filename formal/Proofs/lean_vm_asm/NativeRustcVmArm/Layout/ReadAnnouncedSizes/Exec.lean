module

public import NativeRustcVmArm.Layout.Common
public import NativeRustcVmArm.Arrays.Common
public import Bridge.NativeRustcVmArm.Code.Vm.ReadAnnouncedSizes
public meta import Bridge.NativeRustcVmArm.Code.Vm.ReadAnnouncedSizes
public meta import NativeRustcVmArm.Layout.Common
public meta import NativeRustcVmArm.Arrays.Common

/-!
`b0` saves the registers and calls `memset` on eight cubic scalars, `b1` reads them, `b2`
checks the read, and `b3`–`b10` check that each element is in the base field. `b11` copies out
six row counts and checks the rate, `b12` calls `build_layout`, and `b13` tests its result.
`b14` checks the stack log and returns; `b15` and `b16` return failure.
-/

namespace NativeRustcVmArm.Layout.ReadAnnouncedSizes

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.ReadAnnouncedSizes
open NativeRustcVmArm.Arrays (calleeRegs inSlots keepsAll restores)

@[expose] public section

/-- At the entry: the frame. -/
def entryS : SState := init [(288, true)] (.ptr 0 288)
/-- In the body: the frame, SP its base. -/
def frS : SState := init [(288, true)] (.ptr 0 0)
/-- The success epilogue also reads the layout's stack log via X19. -/
def layS : SState := init [(288, true), (24, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

/-- The prologue's slots. -/
def slots : List (Nat × XReg) := [(240, .X29), (256, .X30), (264, .X21), (272, .X20), (280, .X19)]

/-- The registers the body keeps. -/
def keptRegs : List XReg := calleeRegs.filter fun r ↦ !inSlots slots r

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 frS
sym_block run_b2 := exec b2 frS
sym_block run_b3 := exec b3 frS
sym_block run_b4 := exec b4 frS
sym_block run_b5 := exec b5 frS
sym_block run_b6 := exec b6 frS
sym_block run_b7 := exec b7 frS
sym_block run_b8 := exec b8 frS
sym_block run_b9 := exec b9 frS
sym_block run_b10 := exec b10 frS
sym_block run_b11 := exec b11 frS
sym_block run_b12 := exec b12 frS
sym_block run_b13 := exec b13 frS
sym_block run_b14 := exec b14 layS
sym_block run_b15 := exec b15 frS
sym_block run_b16 := exec b16 frS

public theorem b0_frame : (∀ p ∈ slots, p.1 + 8 ≤ 288 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 288) ∧
    (∀ r ∈ calleeRegs, inSlots slots r = false → (after b0 entryS).reg r = some (.reg r)) := by
  decide +kernel

public theorem read_checks_keep :
    keepsAll frS { after b2 frS with mem := [] } keptRegs = true ∧ (after b2 frS).mem = [] ∧
    keepsAll frS { after b3 frS with mem := [] } keptRegs = true ∧ (after b3 frS).mem = [] ∧
    keepsAll frS { after b4 frS with mem := [] } keptRegs = true ∧ (after b4 frS).mem = [] ∧
    keepsAll frS { after b5 frS with mem := [] } keptRegs = true ∧ (after b5 frS).mem = [] ∧
    keepsAll frS { after b6 frS with mem := [] } keptRegs = true ∧ (after b6 frS).mem = [] ∧
    keepsAll frS { after b7 frS with mem := [] } keptRegs = true ∧ (after b7 frS).mem = [] ∧
    keepsAll frS { after b8 frS with mem := [] } keptRegs = true ∧ (after b8 frS).mem = [] ∧
    keepsAll frS { after b9 frS with mem := [] } keptRegs = true ∧ (after b9 frS).mem = [] ∧
    keepsAll frS { after b10 frS with mem := [] } keptRegs = true ∧ (after b10 frS).mem = [] ∧
    keepsAll frS { after b12 frS with mem := [] } keptRegs = true ∧ (after b12 frS).mem = [] ∧
    keepsAll frS { after b13 frS with mem := [] } keptRegs = true ∧ (after b13 frS).mem = [] := by
  decide +kernel

public theorem b11_facts : keepsAll frS { after b11 frS with mem := [] } keptRegs = true ∧
    (∀ w ∈ (after b11 frS).mem, w.r = 0 ∧ 192 ≤ w.off ∧ w.off + w.n ≤ 240) ∧
    (∀ t < 6, ∀ i < 8, findWrite 0 (192 + 8 * t + i) (after b11 frS).mem =
      some (.load 0 (24 * (t + 1)) 8, i)) := by
  decide +kernel

public theorem restores_b14_b16 : restores slots 288 (after b14 layS) = true ∧
    (after b14 layS).mem = [] ∧ restores slots 288 (after b15 frS) = true ∧
    (after b15 frS).mem = [] ∧ restores slots 288 (after b16 frS) = true ∧
    (after b16 frS).mem = [] := by decide +kernel

/-- `b0` zeros the eight scalar slots, keeping the transcript in X21. -/
public theorem b0_regs : (after b0 entryS).sp = .ptr 0 0 ∧
    (after b0 entryS).reg .X0 = some (.ptr 0 0) ∧ (after b0 entryS).reg .X2 = some (.lit 192) ∧
    (after b0 entryS).reg .X19 = some (.reg .X2) ∧ (after b0 entryS).reg .X20 = some (.reg .X1) ∧
    (after b0 entryS).reg .X21 = some (.reg .X0) := by decide +kernel

/-- `b1` reads the eight scalars into the frame. -/
public theorem b1_regs : (after b1 frS).reg .X0 = some (.reg .X21) ∧
    (after b1 frS).reg .X1 = some (.ptr 0 0) ∧ (after b1 frS).reg .X2 = some (.lit 8) ∧
    keepsAll frS { after b1 frS with mem := [] } keptRegs = true ∧ (after b1 frS).mem = [] := by
  decide +kernel

/-- `b11` loads the memory log and rate, and copies out the row counts. -/
public theorem b11_regs : (after b11 frS).reg .X1 = some (.load 0 0 8) ∧
    (after b11 frS).reg .X21 = some (.load 0 168 8) ∧
    ([XReg.X19, .X20].all fun r ↦ (frS.reg r).isSome && (after b11 frS).reg r == frS.reg r) =
      true := by decide +kernel

/-- `b12` passes the bytecode length, rows and layout to `build_layout`. -/
public theorem b12_regs : (after b12 frS).reg .X0 = some (.reg .X20) ∧
    (after b12 frS).reg .X2 = some (.ptr 0 192) ∧ (after b12 frS).reg .X3 = some (.reg .X19) ∧
    ([XReg.X1, .X19, .X20, .X21].all fun r ↦
      (frS.reg r).isSome && (after b12 frS).reg r == frS.reg r) = true := by decide +kernel

public theorem b13_regs :
    ([XReg.X19, .X21].all fun r ↦ (frS.reg r).isSome && (after b13 frS).reg r == frS.reg r) = true :=
  by decide +kernel

/-- `b14` returns the stack log test and the rate. -/
public theorem b14_regs : (after b14 layS).reg .X0 = some (.ite (SBool.cmp .ult .W64
      (.bin .sub .W64 (.load 1 16 8) (.lit 16)) (.lit 15)).not (.lit 0) (.lit 1)) ∧
    (after b14 layS).reg .X1 = some (.reg .X21) := by decide +kernel

end NativeRustcVmArm.Layout.ReadAnnouncedSizes
