module

public import NativeRustcVmArm.Field.Frame
public import NativeRustcVmArm.Arrays.Common
public meta import NativeRustcVmArm.Arrays.Common
public import NativeRustcVmArm.Code.Vm.ScaledMul
public meta import NativeRustcVmArm.Code.Vm.ScaledMul

/-!
# `Scaled::mul`'s block, run by the symbolic executor (AArch64)

`Scaled::mul` is one straight-line block (`b0`), a leaf: region 0 the tables at X0. Each of its 44
loads reads table `t` at a window of `a`'s limb (`idxS`, bounded by `64`, `bnds`) times 16. rustc
reorders the `eor`s: X0 and X1 are trees of `eor`s whose leaves (`leaves`) are a permutation of the
loads of limb `0`, `1` of each table's entry (`expL`).
-/

namespace NativeRustcVmArm.Field.ScaledMul

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.ScaledMul NativeRustcVmArm.Arrays

set_option Elab.async false

@[expose] public section

/-- Window `j` of the limb in `r`, as rustc extracts it. -/
def idxS (r : XReg) : Nat → Sym
  | 0 => .bin .and .W64 (.reg r) (.lit 63)
  | j => .un (.ubfm (6 * j) (min (6 * j + 5) 63)) .W64 (.reg r)

/-- The windows' bounds. -/
def bnds : List (Sym × Nat) :=
  (List.range 11).flatMap fun j ↦ [(idxS .X1 j, 64), (idxS .X2 j, 64)]

/-- Region 0 the tables at X0, the windows bounded. -/
def startS : SState := init [(22528, false)] .sp [(.X0, .ptr 0 0)] [] bnds

/-- Limb `h / 8` of entry `idxS r j` of table `t`. -/
def entS (r : XReg) (h t j : Nat) : Sym :=
  .loadx 0 (1024 * t + h) (.un (.shift .LSL 4) .W64 (idxS r j)) 8

/-- The loads of limb `h / 8`, window by window. -/
def expL (h : Nat) : List Sym :=
  (List.range 11).flatMap fun j ↦ [entS .X1 h j j, entS .X2 h (11 + j) j]

/-- The leaves of a tree of 64-bit `eor`s. -/
def leaves : Sym → List Sym
  | .bin .eor .W64 a b => leaves a ++ leaves b
  | s => [s]

end

sym_block run_b0 := exec b0 startS

public theorem facts : (after b0 startS).mem = [] ∧ keeps startS (after b0 startS) = true ∧
    (after b0 startS).reg .X30 = some (.reg .X30) ∧
    ((after b0 startS).reg .X0).map (fun v ↦ (leaves v).isPerm (expL 0)) = some true ∧
    ((after b0 startS).reg .X1).map (fun v ↦ (leaves v).isPerm (expL 8)) = some true := by
  decide +kernel

end NativeRustcVmArm.Field.ScaledMul
