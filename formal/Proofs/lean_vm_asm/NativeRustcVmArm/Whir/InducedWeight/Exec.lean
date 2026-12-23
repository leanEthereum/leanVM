module

public import NativeRustcVmArm.Whir.MathFrame
public import Bridge.NativeRustcVmArm.Code.Vm.InducedWeight
public meta import Bridge.NativeRustcVmArm.Code.Vm.InducedWeight
public meta import NativeRustcVmArm.Whir.Common
public meta import NativeRustcVmArm.Whir.MathFrame

/-! Symbolic blocks of the cubic induced weight. The frame is 1296 bytes. The table and
query/point arguments occupy the bottom 576 bytes, then the table-or-`What` buffer; the
current power and cubic product are at 1088 and 1112, below saved registers at 1200. -/

namespace NativeRustcVmArm.Whir.InducedWeight

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.InducedWeight

@[expose] public section

def entryS : SState := init [(1296, true)] (.ptr 0 1296)
def frS : SState := init [(1296, true)] (.ptr 0 0)
def regsS : SState := init [] .sp
def copyS : SState := init [(1296, true)] (.ptr 0 0) [(.X19, .ptr 0 576)]
def queryS : SState := init [(1296, true), (8, false)] (.ptr 0 0) [(.X23, .ptr 1 0)]
/-- Use only the scratch tail as the stack region so the `What` cursor is a disjoint region. -/
def factorS : SState := init [(112, true), (24, false), (8, false)] (.ptr 0 (-1088))
  [(.X24, .ptr 1 0), (.X25, .ptr 2 0)]
def outS : SState := init [(1296, true), (32, false)] (.ptr 0 0) [] [] [] [(.load 0 8 8, 1, 0)]

def slots : List (Nat × XReg) :=
  [(1200, .X29), (1208, .X30), (1216, .X28), (1224, .X27), (1232, .X26), (1240, .X25),
    (1248, .X24), (1256, .X23), (1264, .X22), (1272, .X21), (1280, .X20), (1288, .X19)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 frS
sym_block run_b2 := exec b2 copyS
sym_block run_b3 := exec b3 frS
sym_block run_b4 := exec b4 frS
sym_block run_b5 := exec b5 frS
sym_block run_b6 := exec b6 frS
sym_block run_b7 := exec b7 queryS
sym_block run_b8 := exec b8 frS
sym_block run_b9 := exec b9 frS
sym_block run_b10 := exec b10 factorS
sym_block run_b11 := exec b11 regsS
sym_block run_b12 := exec b12 regsS
sym_block run_b13 := exec b13 frS
sym_block run_b14 := exec b14 regsS
sym_block run_b15 := exec b15 regsS
sym_block run_b16 := exec b16 regsS
sym_block run_b17 := exec b17 outS
sym_block run_b18 := exec b18 (after b17 outS)

public theorem b0_frame : (∀ p ∈ slots, p.1 + 8 ≤ 1296 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 1296) ∧
    (∀ r ∈ freeRegs slots, (after b0 entryS).reg r = some (.reg r)) := by native_decide

public theorem b1_keeps : keepsRegs frS (after b1 frS) (freeRegs slots) = true ∧
    (after b1 frS).mem = [] := by native_decide
public theorem b2_keeps : keepsRegs copyS (after b2 copyS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b2 copyS).mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 16 := by native_decide
public theorem b3_keeps : keepsRegs frS (after b3 frS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b3 frS).mem, w.r = 0 ∧ 72 ≤ w.off ∧ (w.off + w.n ≤ 80 ∨ 1088 ≤ w.off) ∧
      w.off + w.n ≤ 1112 := by native_decide
public theorem b4_keeps : keepsRegs frS (after b4 frS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b4 frS).mem, w.r = 0 ∧ 16 ≤ w.off ∧ (w.off + w.n ≤ 24 ∨ 32 ≤ w.off) ∧
      w.off + w.n ≤ 56 := by native_decide
public theorem b5_keeps : keepsRegs frS (after b5 frS) (freeRegs slots) = true ∧
    (after b5 frS).mem = [] := by native_decide
public theorem b6_keeps : keepsRegs frS (after b6 frS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b6 frS).mem, w.r = 0 ∧ 1088 ≤ w.off ∧ w.off + w.n ≤ 1112 := by native_decide
public theorem b7_keeps : keepsRegs queryS (after b7 queryS) (freeRegs slots) = true ∧
    (after b7 queryS).mem = [] := by native_decide
public theorem b8_keeps : keepsRegs frS (after b8 frS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b8 frS).mem, w.r = 0 ∧ 1112 ≤ w.off ∧ w.off + w.n ≤ 1136 := by native_decide
public theorem b9_keeps : keepsRegs frS (after b9 frS) (freeRegs slots) = true ∧
    (after b9 frS).mem = [] := by native_decide
public theorem b10_keeps : keepsRegs factorS (after b10 factorS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b10 factorS).mem, w.r = 0 ∧ w.off + w.n ≤ 112 := by native_decide
public theorem b11_keeps : keepsRegs regsS (after b11 regsS) (freeRegs slots) = true ∧
    (after b11 regsS).mem = [] := by native_decide
public theorem b12_keeps : keepsRegs regsS (after b12 regsS) (freeRegs slots) = true ∧
    (after b12 regsS).mem = [] := by native_decide
public theorem b13_keeps : keepsRegs frS (after b13 frS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b13 frS).mem, w.r = 0 ∧ 1176 ≤ w.off ∧ w.off + w.n ≤ 1200 := by native_decide
public theorem b14_keeps : keepsRegs regsS (after b14 regsS) (freeRegs slots) = true ∧
    (after b14 regsS).mem = [] := by native_decide
public theorem b15_keeps : keepsRegs regsS (after b15 regsS) (freeRegs slots) = true ∧
    (after b15 regsS).mem = [] := by native_decide
public theorem b16_keeps : keepsRegs regsS (after b16 regsS) (freeRegs slots) = true ∧
    (after b16 regsS).mem = [] := by native_decide
public theorem b18_restores : restores slots 1296 (after b18 (after b17 outS)) = true ∧
    ∀ w ∈ (after b18 (after b17 outS)).mem, w.r = 1 ∧ w.off + w.n ≤ 32 := by native_decide

end NativeRustcVmArm.Whir.InducedWeight
