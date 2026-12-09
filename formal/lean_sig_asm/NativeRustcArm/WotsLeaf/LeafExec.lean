module

public import Elf.Arm.Sym
public import NativeRustcArm.WotsLeaf.Exec
public import NativeRustcArm.Code.Sphincs.WotsLeaf
public meta import NativeRustcArm.Code.Sphincs.WotsLeaf

/-!
# The leaf's blocks `b37` to `b43`, run by the executor

`sFr`: the frame alone with X26 at `F + 3184`, the start of `b37` to `b42`; `s43`: the frame and
the output, with X21 one.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustcArm.Sym NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The start of `b37` to `b42`: the frame, X26 at `F + 3184`. -/
def sFr : SState := init [(3648, true)] (.ptr 0 0) [(.X26, .ptr 0 3184)]

/-- The start of `b43`: the frame and the output (through the pointer at `F + 384`), X21 one. -/
def s43 : SState :=
  init [(3648, true), (91, false)] (.ptr 0 0) [(.X21, .lit 1)] [] [] [(.load 0 384 8, 1, 0)]

end

set_option Elab.async false

sym_block run_b37 := exec b37 sFr
sym_block run_b38 := exec b38 sFr
sym_block run_b39 := exec b39 sFr
sym_block run_b40 := exec b40 sFr
sym_block run_b41 := exec b41 sFr
sym_block run_b42 := exec b42 sFr
sym_block run_b43 := exec b43 s43

public theorem b37_regs : (after b37 sFr).reg .X0 = some (.ptr 0 504) ∧
    (after b37 sFr).reg .X1 = some (.ptr 0 1800) ∧ (after b37 sFr).reg .X2 = some (.lit 1296) ∧
    (after b37 sFr).mem = [] ∧ (after b37 sFr).sp = .ptr 0 0 := by
  decide +kernel

public theorem b38_regs : (after b38 sFr).reg .X0 = some (.ptr 0 1800) ∧
    (after b38 sFr).reg .X1 = some (.lit 0) ∧ (after b38 sFr).reg .X2 = some (.lit 344) ∧
    (after b38 sFr).reg .X21 = some (.lit 1) ∧ (after b38 sFr).sp = .ptr 0 0 := by
  decide +kernel

public theorem b38_mem : ∀ w ∈ (after b38 sFr).mem, w.r = 0 ∧ 504 ≤ w.off ∧ w.off + w.n ≤ 3552 := by
  decide +kernel

public theorem b38_mem2 : ∀ w ∈ (after b38 sFr).mem, w.r = 0 ∧ 3208 ≤ w.off ∧ w.off + w.n ≤ 3230 := by
  decide +kernel

public theorem b38_cov : covers (after b38 sFr).mem 0 3218 4 (.load 0 12 4) = true ∧
    covers (after b38 sFr).mem 0 3209 8 (.load 0 16 8) = true ∧
    covers (after b38 sFr).mem 0 3222 8 (.lit 0) = true ∧
    covers (after b38 sFr).mem 0 3208 1 (.load 0 28 4) = true ∧
    covers (after b38 sFr).mem 0 3217 1 (.lit 1) = true := by
  decide +kernel

public theorem b39_regs : (after b39 sFr).reg .X0 = some (.ptr 0 1800) ∧
    (after b39 sFr).reg .X1 = some (.reg .X20) ∧ (after b39 sFr).reg .X2 = some (.lit 18) ∧
    (after b39 sFr).mem = [] ∧ (after b39 sFr).sp = .ptr 0 0 := by
  decide +kernel

public theorem b40_regs : (after b40 sFr).reg .X0 = some (.ptr 0 1800) ∧
    (after b40 sFr).reg .X1 = some (.ptr 0 3208) ∧ (after b40 sFr).reg .X2 = some (.lit 22) ∧
    (after b40 sFr).mem = [] ∧ (after b40 sFr).sp = .ptr 0 0 := by
  decide +kernel

public theorem b41_regs : (after b41 sFr).reg .X0 = some (.ptr 0 1800) ∧
    (after b41 sFr).reg .X1 = some (.ptr 0 504) ∧ (after b41 sFr).reg .X2 = some (.lit 1296) ∧
    (after b41 sFr).mem = [] ∧ (after b41 sFr).sp = .ptr 0 0 := by
  decide +kernel

public theorem b42_regs : (after b42 sFr).reg .X0 = some (.ptr 0 3096) ∧
    (after b42 sFr).reg .X1 = some (.ptr 0 1800) ∧
    (after b42 sFr).mem = [] ∧ (after b42 sFr).sp = .ptr 0 0 := by
  decide +kernel

public theorem b43_sp : (after b43 s43).sp = .ptr 0 0 := by decide +kernel

public theorem b43_mem : ∀ w ∈ (after b43 s43).mem,
    (w.r = 1 ∧ w.off + w.n ≤ 91) ∨ (w.r = 0 ∧ 1800 ≤ w.off ∧ w.off + w.n ≤ 1890) := by
  decide +kernel

public theorem b43_cov : (∀ j < 9, covers (after b43 s43).mem 1 (1 + 8 * j) 8 (.load 0 (432 + 8 * j) 8) = true) ∧
    covers (after b43 s43).mem 1 73 8 (.load 0 3096 8) = true ∧
    covers (after b43 s43).mem 1 81 8 (.load 0 3104 8) = true ∧
    covers (after b43 s43).mem 1 89 2 (.load 0 3112 2) = true ∧
    covers (after b43 s43).mem 1 0 1 (.lit 1) = true := by
  decide +kernel

end NativeRustcArm.WotsLeaf
