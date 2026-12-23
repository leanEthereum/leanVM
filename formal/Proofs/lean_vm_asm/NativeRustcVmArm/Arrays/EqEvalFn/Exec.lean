module

public import NativeRustcVmArm.Whir.MathFrame
public import Bridge.NativeRustcVmArm.Code.Vm.EqEvalFnOfProgramEvaluate
public meta import Bridge.NativeRustcVmArm.Code.Vm.EqEvalFnOfProgramEvaluate
public meta import NativeRustcVmArm.Whir.Common
public meta import NativeRustcVmArm.Whir.MathFrame

/-! Symbolic blocks for `eq_eval_fn` on AArch64: three limbs at frame offsets 8, 32, and 72
hold the accumulator, its copy for `EW::mul`, and the current factor. -/

namespace NativeRustcVmArm.Arrays.EqEvalFn

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate
open NativeRustcVmArm.Whir (after keepsRegs freeRegs restores)

@[expose] public section

def entryS : SState := init [(144, true)] (.ptr 0 144)
def regsS : SState := init [] .sp
def stepS : SState := init [(144, true), (24, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]
def exitS : SState := init [(144, true), (24, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

def slots : List (Nat × XReg) :=
  [(96, .X30), (104, .X23), (112, .X22), (120, .X21), (128, .X20), (136, .X19)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 regsS
sym_block run_b2 := exec b2 stepS
sym_block run_b3 := exec b3 regsS
sym_block run_b4 := exec b4 exitS

public theorem entry_frame :
    (∀ p ∈ slots, p.1 + 8 ≤ 144 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 144) ∧
    (∀ r ∈ freeRegs slots, (after b0 entryS).reg r = some (.reg r)) := by native_decide

public theorem init_acc :
    (∀ i < 8, findWrite 0 (8 + i) (after b0 entryS).mem = some (.lit 1, i) ∧
      findWrite 0 (16 + i) (after b0 entryS).mem = some (.lit 0, i) ∧
      findWrite 0 (24 + i) (after b0 entryS).mem = some (.lit 0, i)) := by native_decide

public theorem b1_keeps : keepsRegs regsS (after b1 regsS) (freeRegs slots) = true ∧
    (after b1 regsS).mem = [] := by native_decide

public theorem b2_keeps : keepsRegs stepS (after b2 stepS) (freeRegs slots) = true ∧
    (∀ w ∈ (after b2 stepS).mem, w.r = 0 ∧ 32 ≤ w.off ∧ w.off + w.n ≤ 96) := by native_decide

public theorem b3_keeps : keepsRegs regsS (after b3 regsS) (freeRegs slots) = true ∧
    (after b3 regsS).mem = [] := by native_decide

public theorem b4_restores : restores slots 144 (after b4 exitS) = true ∧
    (∀ w ∈ (after b4 exitS).mem, w.r = 1 ∧ w.off + w.n ≤ 24) := by native_decide

end NativeRustcVmArm.Arrays.EqEvalFn
