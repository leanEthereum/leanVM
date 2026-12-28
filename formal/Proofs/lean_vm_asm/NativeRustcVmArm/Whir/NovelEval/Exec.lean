module

public import NativeRustcVmArm.Whir.MathFrame
public import Bridge.NativeRustcVmArm.Code.Vm.NovelEval
public meta import Bridge.NativeRustcVmArm.Code.Vm.NovelEval
public meta import NativeRustcVmArm.Whir.Common

/-! The 432-byte frame holds a 32-word basis at offset 80, then six saved pairs. -/

namespace NativeRustcVmArm.Whir.NovelEval

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.NovelEval

@[expose] public section

def entryS : SState := init [(432, true)] (.ptr 0 432)
def regsS : SState := init [] .sp
def frameS : SState := init [(432, true)] (.ptr 0 0)
/-- Frame plus the current scalar, with X22 still denoting the start of the slice. -/
def valueS (j : Nat) : SState :=
  init [(432, true), (8, false)] (.ptr 0 0) [(.X22, .ptr 1 (-(8 * j : Int)))]

def basisS (j : Option Nat) : SState := j.elim frameS valueS

def sumS : SState := init [(24, false), (8, false)] .sp [(.X28, .ptr 0 16), (.X29, .ptr 1 0)]
def outS : SState := init [(432, true), (32, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

def slots : List (Nat × XReg) :=
  [(336, .X29), (344, .X30), (352, .X28), (360, .X27), (368, .X26), (376, .X25),
    (384, .X24), (392, .X23), (400, .X22), (408, .X21), (416, .X20), (424, .X19)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 regsS
sym_block run_b8 := exec b8 regsS
sym_block run_b9 := exec b9 regsS
sym_block run_b10 := exec b10 regsS
sym_block run_b11 := exec b11 regsS
sym_block run_b12 := exec b12 regsS
sym_block run_b13 := exec b13 sumS
sym_block run_b14 := exec b14 regsS
sym_block run_b15 := exec b15 regsS
sym_block run_b16 := exec b16 regsS
sym_block run_b17 := exec b17 regsS
sym_block run_b18 := exec b18 regsS
sym_block run_b19 := exec b19 outS
sym_block run_b20 := exec b20 outS
sym_block run_b20_some := exec b20 (after b19 outS)

sym_block run_basis2 := exec b2 (basisS none)
sym_block run_basis3 := exec b3 (basisS none)
sym_block run_basis4 := exec b4 (basisS (some 0))
sym_block run_basis5 := exec b5 (basisS none)
sym_block run_basis6 := exec b6 (basisS none)
sym_block run_basis7 := exec b7 (basisS none)
sym_block run_basis21 := exec b21 (basisS (some 1))
sym_block run_basis22 := exec b22 (basisS none)
sym_block run_basis23 := exec b23 (basisS none)
sym_block run_basis24 := exec b24 (basisS none)
sym_block run_basis25 := exec b25 (basisS (some 2))
sym_block run_basis26 := exec b26 (basisS none)
sym_block run_basis27 := exec b27 (basisS none)
sym_block run_basis28 := exec b28 (basisS none)
sym_block run_basis29 := exec b29 (basisS none)
sym_block run_basis30 := exec b30 (basisS none)
sym_block run_basis31 := exec b31 (basisS (some 3))
sym_block run_basis32 := exec b32 (basisS none)
sym_block run_basis33 := exec b33 (basisS none)
sym_block run_basis34 := exec b34 (basisS none)
sym_block run_basis35 := exec b35 (basisS none)
sym_block run_basis36 := exec b36 (basisS none)
sym_block run_basis37 := exec b37 (basisS none)
sym_block run_basis38 := exec b38 (basisS none)
sym_block run_basis39 := exec b39 (basisS none)
sym_block run_basis40 := exec b40 (basisS (some 4))
sym_block run_basis41 := exec b41 (basisS none)
sym_block run_basis42 := exec b42 (basisS none)
sym_block run_basis43 := exec b43 (basisS none)
sym_block run_basis44 := exec b44 (basisS none)
sym_block run_basis45 := exec b45 (basisS none)
sym_block run_basis46 := exec b46 (basisS none)
sym_block run_basis47 := exec b47 (basisS none)
sym_block run_basis48 := exec b48 (basisS none)
sym_block run_basis49 := exec b49 (basisS none)
sym_block run_basis50 := exec b50 (basisS none)
sym_block run_basis51 := exec b51 (basisS none)
sym_block run_basis52 := exec b52 (basisS none)
sym_block run_basis53 := exec b53 (basisS none)
sym_block run_basis54 := exec b54 (basisS none)
sym_block run_basis55 := exec b55 (basisS none)
sym_block run_basis56 := exec b56 (basisS none)
sym_block run_basis57 := exec b57 (basisS none)
sym_block run_basis58 := exec b58 (basisS none)
sym_block run_basis59 := exec b59 (basisS none)

public theorem b0_frame : (∀ p ∈ slots, p.1 + 8 ≤ 432 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 432) ∧
    (∀ r ∈ freeRegs slots, (after b0 entryS).reg r = some (.reg r)) := by decide +kernel

public theorem b1_keeps : keepsRegs regsS (after b1 regsS) (freeRegs slots) = true ∧
    (after b1 regsS).mem = [] := by decide +kernel
public theorem b8_keeps : keepsRegs regsS (after b8 regsS) (freeRegs slots) = true ∧
    (after b8 regsS).mem = [] := by decide +kernel
public theorem b9_keeps : keepsRegs regsS (after b9 regsS) (freeRegs slots) = true ∧
    (after b9 regsS).mem = [] := by decide +kernel
public theorem b10_keeps : keepsRegs regsS (after b10 regsS) (freeRegs slots) = true ∧
    (after b10 regsS).mem = [] := by decide +kernel
public theorem b11_keeps : keepsRegs regsS (after b11 regsS) (freeRegs slots) = true ∧
    (after b11 regsS).mem = [] := by decide +kernel
public theorem b12_keeps : keepsRegs regsS (after b12 regsS) (freeRegs slots) = true ∧
    (after b12 regsS).mem = [] := by decide +kernel
public theorem b14_keeps : keepsRegs regsS (after b14 regsS) (freeRegs slots) = true ∧
    (after b14 regsS).mem = [] := by decide +kernel
public theorem b15_keeps : keepsRegs regsS (after b15 regsS) (freeRegs slots) = true ∧
    (after b15 regsS).mem = [] := by decide +kernel
public theorem b16_keeps : keepsRegs regsS (after b16 regsS) (freeRegs slots) = true ∧
    (after b16 regsS).mem = [] := by decide +kernel
public theorem b17_keeps : keepsRegs regsS (after b17 regsS) (freeRegs slots) = true ∧
    (after b17 regsS).mem = [] := by decide +kernel
public theorem b18_keeps : keepsRegs regsS (after b18 regsS) (freeRegs slots) = true ∧
    (after b18 regsS).mem = [] := by decide +kernel
public theorem b13_keeps : keepsRegs sumS (after b13 sumS) (freeRegs slots) = true ∧
    (after b13 sumS).mem = [] := by decide +kernel
public theorem b20_restores : restores slots 432 (after b20 outS) = true ∧
    ∀ w ∈ (after b20 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 32 := by decide +kernel
public theorem b20_some_restores : restores slots 432 (after b20 (after b19 outS)) = true ∧
    ∀ w ∈ (after b20 (after b19 outS)).mem, w.r = 1 ∧ w.off + w.n ≤ 32 := by decide +kernel

/-- Every unrolled basis block writes solely in the unsaved part of the frame. -/
@[expose] public def basisWrites (j : Option Nat) (ds : List Directive) : Prop :=
  keepsRegs (basisS j) (after ds (basisS j)) (freeRegs slots) = true ∧
    ∀ w ∈ (after ds (basisS j)).mem, w.r = 0 ∧ w.off + w.n ≤ 336

public theorem basis2_writes : basisWrites none b2 := by
  unfold basisWrites
  decide +kernel
public theorem basis3_writes : basisWrites none b3 := by
  unfold basisWrites
  decide +kernel
public theorem basis4_writes : basisWrites (some 0) b4 := by
  unfold basisWrites
  decide +kernel
public theorem basis5_writes : basisWrites none b5 := by
  unfold basisWrites
  decide +kernel
public theorem basis6_writes : basisWrites none b6 := by
  unfold basisWrites
  decide +kernel
public theorem basis7_writes : basisWrites none b7 := by
  unfold basisWrites
  decide +kernel
public theorem basis21_writes : basisWrites (some 1) b21 := by
  unfold basisWrites
  decide +kernel
public theorem basis22_writes : basisWrites none b22 := by
  unfold basisWrites
  decide +kernel
public theorem basis23_writes : basisWrites none b23 := by
  unfold basisWrites
  decide +kernel
public theorem basis24_writes : basisWrites none b24 := by
  unfold basisWrites
  decide +kernel
public theorem basis25_writes : basisWrites (some 2) b25 := by
  unfold basisWrites
  decide +kernel
public theorem basis26_writes : basisWrites none b26 := by
  unfold basisWrites
  decide +kernel
public theorem basis27_writes : basisWrites none b27 := by
  unfold basisWrites
  decide +kernel
public theorem basis28_writes : basisWrites none b28 := by
  unfold basisWrites
  decide +kernel
public theorem basis29_writes : basisWrites none b29 := by
  unfold basisWrites
  decide +kernel
public theorem basis30_writes : basisWrites none b30 := by
  unfold basisWrites
  decide +kernel
public theorem basis31_writes : basisWrites (some 3) b31 := by
  unfold basisWrites
  decide +kernel
public theorem basis32_writes : basisWrites none b32 := by
  unfold basisWrites
  decide +kernel
public theorem basis33_writes : basisWrites none b33 := by
  unfold basisWrites
  decide +kernel
public theorem basis34_writes : basisWrites none b34 := by
  unfold basisWrites
  decide +kernel
public theorem basis35_writes : basisWrites none b35 := by
  unfold basisWrites
  decide +kernel
public theorem basis36_writes : basisWrites none b36 := by
  unfold basisWrites
  decide +kernel
public theorem basis37_writes : basisWrites none b37 := by
  unfold basisWrites
  decide +kernel
public theorem basis38_writes : basisWrites none b38 := by
  unfold basisWrites
  decide +kernel
public theorem basis39_writes : basisWrites none b39 := by
  unfold basisWrites
  decide +kernel
public theorem basis40_writes : basisWrites (some 4) b40 := by
  unfold basisWrites
  decide +kernel
public theorem basis41_writes : basisWrites none b41 := by
  unfold basisWrites
  decide +kernel
public theorem basis42_writes : basisWrites none b42 := by
  unfold basisWrites
  decide +kernel
public theorem basis43_writes : basisWrites none b43 := by
  unfold basisWrites
  decide +kernel
public theorem basis44_writes : basisWrites none b44 := by
  unfold basisWrites
  decide +kernel
public theorem basis45_writes : basisWrites none b45 := by
  unfold basisWrites
  decide +kernel
public theorem basis46_writes : basisWrites none b46 := by
  unfold basisWrites
  decide +kernel
public theorem basis47_writes : basisWrites none b47 := by
  unfold basisWrites
  decide +kernel
public theorem basis48_writes : basisWrites none b48 := by
  unfold basisWrites
  decide +kernel
public theorem basis49_writes : basisWrites none b49 := by
  unfold basisWrites
  decide +kernel
public theorem basis50_writes : basisWrites none b50 := by
  unfold basisWrites
  decide +kernel
public theorem basis51_writes : basisWrites none b51 := by
  unfold basisWrites
  decide +kernel
public theorem basis52_writes : basisWrites none b52 := by
  unfold basisWrites
  decide +kernel
public theorem basis53_writes : basisWrites none b53 := by
  unfold basisWrites
  decide +kernel
public theorem basis54_writes : basisWrites none b54 := by
  unfold basisWrites
  decide +kernel
public theorem basis55_writes : basisWrites none b55 := by
  unfold basisWrites
  decide +kernel
public theorem basis56_writes : basisWrites none b56 := by
  unfold basisWrites
  decide +kernel
public theorem basis57_writes : basisWrites none b57 := by
  unfold basisWrites
  decide +kernel
public theorem basis58_writes : basisWrites none b58 := by
  unfold basisWrites
  decide +kernel
public theorem basis59_writes : basisWrites none b59 := by
  unfold basisWrites
  decide +kernel

end NativeRustcVmArm.Whir.NovelEval
