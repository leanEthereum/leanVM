module

public import NativeRustcVmArm.Arrays.Common
public import NativeRustcVmArm.Whir.MathFrame
public import Bridge.NativeRustcVmArm.Code.Vm.EqEval
public meta import Bridge.NativeRustcVmArm.Code.Vm.EqEval
public meta import NativeRustcVmArm.Arrays.Common
public meta import NativeRustcVmArm.Whir.MathFrame

namespace NativeRustcVmArm.Arrays.EqEval

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.EqEval

@[expose] public section

/-- The prologue's saved registers, above the accumulator and the two multiply arguments. -/
def slots : List (Nat × XReg) := [(96, .X30), (112, .X22), (120, .X21), (128, .X20), (136, .X19)]

def entryS : SState := init [(144, true)] (.ptr 0 144)
def regsS : SState := init [] .sp
/-- The two slice elements may alias. Separate the interleaved loads so that each run
exposes only the frame and one slice element. -/
def b2a : List Directive := b2.take 8
def b2b : List Directive := (b2.drop 8).take 6
def b2c : List Directive := b2.drop 14

def leftS : SState := init [(144, true), (24, false)] (.ptr 0 0) [(XReg.X21, .ptr 1 0)]
def rightS : SState := init [(144, true), (24, false)] (.ptr 0 0) [(XReg.X20, .ptr 1 0)]

/-- The indirect result is written only after all slice loads have completed. -/
def exitS : SState := init [(144, true), (24, false)] (.ptr 0 0) [(XReg.X19, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 regsS
sym_block run_b2a := exec b2a leftS
sym_block run_b2b := exec b2b rightS
sym_block run_b2c := exec b2c leftS
sym_block run_b3 := exec b3 regsS
sym_block run_b4 := exec b4 exitS

public theorem entry_frame : (∀ p ∈ slots, p.1 + 8 ≤ 144 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 144) ∧
    (∀ r ∈ Whir.freeRegs slots, (after b0 entryS).reg r = some (.reg r)) := by native_decide

public theorem b1_keeps : Whir.keepsRegs regsS (after b1 regsS) (Whir.freeRegs slots) = true ∧
    (after b1 regsS).mem = [] := by native_decide

public theorem b2a_keeps : Whir.keepsRegs leftS (after b2a leftS) (Whir.freeRegs slots) = true ∧
    ∀ w ∈ (after b2a leftS).mem, w.r = 0 ∧ 32 ≤ w.off ∧ w.off + w.n ≤ 48 := by native_decide

public theorem b2b_keeps : Whir.keepsRegs rightS (after b2b rightS) (Whir.freeRegs slots) = true ∧
    ∀ w ∈ (after b2b rightS).mem, w.r = 0 ∧ 48 ≤ w.off ∧ w.off + w.n ≤ 64 := by native_decide

public theorem b2c_keeps : Whir.keepsRegs leftS (after b2c leftS) (Whir.freeRegs slots) = true ∧
    ∀ w ∈ (after b2c leftS).mem, w.r = 0 ∧ 64 ≤ w.off ∧ w.off + w.n ≤ 96 := by native_decide

public theorem b3_keeps : Whir.keepsRegs regsS (after b3 regsS) (Whir.freeRegs slots) = true ∧
    (after b3 regsS).mem = [] := by native_decide

public theorem b4_restores : restores slots 144 (after b4 exitS) = true ∧
    ∀ w ∈ (after b4 exitS).mem, w.r = 1 ∧ w.off + w.n ≤ 24 := by native_decide

end NativeRustcVmArm.Arrays.EqEval
