module

public import NativeRustcVmArm.Layout.Common
public import NativeRustcVmArm.Arrays.Common
public import Bridge.NativeRustcVmArm.Code.Vm.ConstraintsW
public meta import Bridge.NativeRustcVmArm.Code.Vm.ConstraintsW
public meta import NativeRustcVmArm.Layout.Common
public meta import NativeRustcVmArm.Arrays.Common

/-! Native blocks for `constraints_w`. The first 96 bytes of the frame contain the cubic
arguments and products; the last 48 hold the saved registers. -/

namespace NativeRustcVmArm.Layout.ConstraintsW

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.ConstraintsW
open NativeRustcVmArm.Arrays (calleeRegs inSlots keepsAll restores)

@[expose] public section

def entryS : SState := init [(144, true)] (.ptr 0 144)
def frameS : SState := init [(144, true)] (.ptr 0 0)
def rowS (n : Nat) : SState := init [(144, true), (n, false)] (.ptr 0 0) [(.X1, .ptr 1 0)]
def outS : SState := init [(144, true), (48, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

def slots : List (Nat × XReg) := [(96, .X30), (112, .X22), (120, .X21), (128, .X20), (136, .X19)]
def keptRegs : List XReg := calleeRegs.filter fun r ↦ !inSlots slots r

/-- The non-call setup blocks keep these arguments while filling local slots. -/
def SetupOk (S T : SState) : Bool :=
  keepsAll S {T with mem := []} keptRegs &&
    ([XReg.X1, .X2, .X19].all fun r ↦ (S.reg r).isSome && T.reg r == S.reg r)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b2 := exec b2 (rowS 144)
sym_block run_b3 := exec b3 (rowS 312)
sym_block run_b4 := exec b4 frameS
sym_block run_b5 := exec b5 (after b0 entryS)
sym_block run_b6 := exec b6 frameS
sym_block run_b7 := exec b7 frameS
sym_block run_b8 := exec b8 frameS
sym_block run_b9 := exec b9 outS
sym_block run_b10 := exec b10 outS
sym_block run_b11 := exec b11 (rowS 336)

public theorem b1_frame : (∀ p ∈ slots, p.1 + 8 ≤ 144 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b1 (after b0 entryS)).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b1 (after b0 entryS)).mem, w.r = 0 ∧ w.off + w.n ≤ 144) ∧
    (∀ r ∈ calleeRegs, inSlots slots r = false → (after b1 (after b0 entryS)).reg r = some (.reg r)) := by
  decide +kernel

public theorem b5_keeps : keeps entryS (after b5 (after b0 entryS)) = true ∧
    (after b5 (after b0 entryS)).mem = [] := by decide +kernel

public theorem b2_facts : SetupOk (rowS 144) (after b2 (rowS 144)) = true ∧
    (∀ w ∈ (after b2 (rowS 144)).mem, w.r = 0 ∧ 72 ≤ w.off ∧ w.off + w.n ≤ 96) ∧
    (∀ j ∈ [0, 8, 16], ∀ i < 8, findWrite 0 (72 + j + i) (after b2 (rowS 144)).mem =
      some (.load 1 (120 + j) 8, i)) := by decide +kernel

public theorem b3_facts : SetupOk (rowS 312) (after b3 (rowS 312)) = true ∧
    (∀ w ∈ (after b3 (rowS 312)).mem, w.r = 0 ∧ 48 ≤ w.off ∧ w.off + w.n ≤ 72) ∧
    (∀ j ∈ [0, 8, 16], ∀ i < 8, findWrite 0 (48 + j + i) (after b3 (rowS 312)).mem =
      some (.load 1 (288 + j) 8, i)) := by decide +kernel

public theorem b6_facts : SetupOk frameS (after b6 frameS) = true ∧
    (∀ w ∈ (after b6 frameS).mem, w.r = 0 ∧ 72 ≤ w.off ∧ w.off + w.n ≤ 96) ∧
    (∀ j ∈ [0, 8, 16], ∀ i < 8, findWrite 0 (72 + j + i) (after b6 frameS).mem = some (.lit 0, i)) := by
  decide +kernel

public theorem b7_facts : SetupOk frameS (after b7 frameS) = true ∧
    (∀ w ∈ (after b7 frameS).mem, w.r = 0 ∧ 48 ≤ w.off ∧ w.off + w.n ≤ 72) ∧
    (∀ j ∈ [0, 8, 16], ∀ i < 8, findWrite 0 (48 + j + i) (after b7 frameS).mem = some (.lit 0, i)) := by
  decide +kernel

public theorem b9_facts : keepsAll outS { after b9 outS with mem := [] } keptRegs = true ∧
    (∀ w ∈ (after b9 outS).mem, (w.r = 0 ∧ w.off + w.n ≤ 96) ∨ (w.r = 1 ∧ w.off + w.n ≤ 24)) ∧
    (∀ i < 8, findWrite 1 (0 + i) (after b9 outS).mem = some (.bin .eor .W64 (.load 0 24 8) (.reg .X20), i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) (after b9 outS).mem = some (.bin .eor .W64 (.load 0 32 8) (.reg .X21), i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) (after b9 outS).mem = some (.bin .eor .W64 (.load 0 40 8) (.reg .X22), i)) ∧
    (∀ i < 8, findWrite 0 (24 + i) (after b9 outS).mem = some (.bin .eor .W64 (.reg .X20) (.lit 1), i)) ∧
    (∀ i < 8, findWrite 0 (32 + i) (after b9 outS).mem = some (.reg .X21, i)) ∧
    (∀ i < 8, findWrite 0 (40 + i) (after b9 outS).mem = some (.reg .X22, i)) ∧
    firstOverlap 0 72 24 (after b9 outS).mem = none := by decide +kernel

public theorem b10_facts : restores slots 144 (after b10 outS) = true ∧
    (∀ w ∈ (after b10 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 48) ∧
    (∀ j ∈ [0, 8, 16], ∀ i < 8, findWrite 1 (24 + j + i) (after b10 outS).mem = some (.load 0 j 8, i)) ∧
    firstOverlap 1 0 24 (after b10 outS).mem = none := by decide +kernel

end NativeRustcVmArm.Layout.ConstraintsW
