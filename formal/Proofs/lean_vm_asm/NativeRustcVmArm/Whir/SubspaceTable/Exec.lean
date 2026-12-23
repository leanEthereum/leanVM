module

public import NativeRustcVmArm.Whir.MathFrame
public import Bridge.NativeRustcVmArm.Code.Vm.SubspaceTable
public meta import Bridge.NativeRustcVmArm.Code.Vm.SubspaceTable
public meta import NativeRustcVmArm.Whir.Common
public meta import NativeRustcVmArm.Whir.MathFrame

/-!
# `subspace_table`'s blocks, run by the symbolic executor

The frame is 864 bytes below the entry's SP: from SP the spilled `out` at 8, the layer (31 words)
at 16, the table's `Buf` (`len` at 264, the pairs from 272), the saved registers from 768.
- `entryS`: save registers, spill the output pointer and call `memset`.
- `vecS` and `tailS`: initialize the layer in groups of four, then word by word.
- `rootS` and `pushS`: load the new root and append its root/inverse pair.
- `exitS`: write the success tag and restore the caller frame.
-/

namespace NativeRustcVmArm.Whir.SubspaceTable

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.SubspaceTable

@[expose] public section

/-- The new root's address in `b16`. -/
def rAddr : Sym :=
  .bin .add .W64 (.reg .X28) (.un (.memExtend ⟨.UXTX, .E3⟩) .W64 (.reg .X26))
/-- The pushed pair's address in `b17`. -/
def pAddr : Sym := .bin .add .W64 (.reg .X27) (.un (.shift .LSL 4) .W64 (.reg .X25))

def entryS : SState := init [(864, true)] (.ptr 0 864)
def regsS : SState := init [] .sp
def frS : SState := init [(864, true)] (.ptr 0 0)
def wordS : SState := init [(8, false)] .sp [(.X19, .ptr 0 0)]
def vecS : SState := init [(32, false)] .sp [(.X11, .ptr 0 16)]
def tailS : SState := init [(8, false)] .sp [(.X9, .ptr 0 0)]
def rootS : SState := init [(8, false)] .sp [] [] [] [(rAddr, 0, 0)]
def pushS : SState := init [(16, false)] .sp [] [] [] [(pAddr, 0, 0)]
def exitS : SState := init [(864, true), (8, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

/-- The prologue's slots. -/
def slots : List (Nat × XReg) :=
  [(768, .X29), (776, .X30), (784, .X28), (792, .X27), (800, .X26), (808, .X25),
    (816, .X24), (824, .X23), (832, .X22), (840, .X21), (848, .X20), (856, .X19)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 regsS
sym_block run_b2 := exec b2 regsS
sym_block run_b3 := exec b3 regsS
sym_block run_b4 := exec b4 regsS
sym_block run_b5 := exec b5 vecS
sym_block run_b6 := exec b6 regsS
sym_block run_b7 := exec b7 regsS
sym_block run_b8 := exec b8 tailS
sym_block run_b9 := exec b9 frS
sym_block run_b10 := exec b10 frS
sym_block run_b11 := exec b11 regsS
sym_block run_b12 := exec b12 regsS
sym_block run_b13 := exec b13 wordS
sym_block run_b14 := exec b14 regsS
sym_block run_b15 := exec b15 wordS
sym_block run_b16 := exec b16 rootS
sym_block run_b17 := exec b17 pushS
sym_block run_b18 := exec b18 frS

public theorem b0_frame : (∀ p ∈ slots, p.1 + 8 ≤ 864 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 864) ∧
    (∀ r ∈ freeRegs slots, (after b0 entryS).reg r = some (.reg r)) := by
  native_decide

public theorem b1_keeps : keepsRegs regsS (after b1 regsS) (freeRegs slots) = true ∧
    (after b1 regsS).mem = [] := by native_decide
public theorem b2_keeps : keepsRegs regsS (after b2 regsS) (freeRegs slots) = true ∧
    (after b2 regsS).mem = [] := by native_decide
public theorem b3_keeps : keepsRegs regsS (after b3 regsS) (freeRegs slots) = true ∧
    (after b3 regsS).mem = [] := by native_decide
public theorem b4_keeps : keepsRegs regsS (after b4 regsS) (freeRegs slots) = true ∧
    (after b4 regsS).mem = [] := by native_decide
public theorem b5_keeps : keepsRegs vecS (after b5 vecS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b5 vecS).mem, w.r = 0 ∧ w.off + w.n ≤ 32 := by native_decide
public theorem b6_keeps : keepsRegs regsS (after b6 regsS) (freeRegs slots) = true ∧
    (after b6 regsS).mem = [] := by native_decide
public theorem b7_keeps : keepsRegs regsS (after b7 regsS) (freeRegs slots) = true ∧
    (after b7 regsS).mem = [] := by native_decide
public theorem b8_keeps : keepsRegs tailS (after b8 tailS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b8 tailS).mem, w.r = 0 ∧ w.off + w.n ≤ 8 := by native_decide
public theorem b9_keeps : keepsRegs frS (after b9 frS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b9 frS).mem, w.r = 0 ∧ 264 ≤ w.off ∧ w.off + w.n ≤ 768 := by native_decide
public theorem b10_keeps : keepsRegs frS (after b10 frS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b10 frS).mem, w.r = 0 ∧ 272 ≤ w.off ∧ w.off + w.n ≤ 288 := by native_decide
public theorem b11_keeps : keepsRegs regsS (after b11 regsS) (freeRegs slots) = true ∧
    (after b11 regsS).mem = [] := by native_decide
public theorem b12_keeps : keepsRegs regsS (after b12 regsS) (freeRegs slots) = true ∧
    (after b12 regsS).mem = [] := by native_decide
public theorem b13_keeps : keepsRegs wordS (after b13 wordS) (freeRegs slots) = true ∧
    (after b13 wordS).mem = [] := by native_decide
public theorem b14_keeps : keepsRegs regsS (after b14 regsS) (freeRegs slots) = true ∧
    (after b14 regsS).mem = [] := by native_decide
public theorem b15_keeps : keepsRegs wordS (after b15 wordS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b15 wordS).mem, w.r = 0 ∧ w.off + w.n ≤ 8 := by native_decide
public theorem b16_keeps : keepsRegs rootS (after b16 rootS) (freeRegs slots) = true ∧
    (after b16 rootS).mem = [] := by native_decide
public theorem b17_keeps : keepsRegs pushS (after b17 pushS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b17 pushS).mem, w.r = 0 ∧ w.off + w.n ≤ 16 := by native_decide
public theorem b18_keeps : keepsRegs frS (after b18 frS) (freeRegs slots) = true ∧
    ∀ w ∈ (after b18 frS).mem, w.r = 0 ∧ 264 ≤ w.off ∧ w.off + w.n ≤ 272 := by native_decide
sym_block run_b19 := exec b19 exitS

public theorem b19_restores : restores slots 864 (after b19 exitS) = true ∧
    ∀ w ∈ (after b19 exitS).mem, w.r = 1 ∧ w.off + w.n ≤ 8 := by native_decide

end NativeRustcVmArm.Whir.SubspaceTable
