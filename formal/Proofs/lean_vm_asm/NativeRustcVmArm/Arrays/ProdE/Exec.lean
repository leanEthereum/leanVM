module

public import NativeRustcVmArm.Arrays.Dot.Frame
public import Bridge.NativeRustcVmArm.Code.Vm.ProdE
public meta import Bridge.NativeRustcVmArm.Code.Vm.ProdE
public meta import NativeRustcVmArm.Arrays.Common
public meta import NativeRustcVmArm.Field.Call

namespace NativeRustcVmArm.Arrays.ProdE

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.ProdE

@[expose] public section

abbrev entryS : SState := init [(96, true)] (.ptr 0 96)
abbrev frameS : SState := init [(96, true)] (.ptr 0 0)
abbrev exitS : SState := init [(96, true), (24, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

-- Result at [sp+8]; copy of the previous result at [sp+32]; saved registers at [sp+64].
def slots : List (Nat × XReg) := [(64, .X30), (72, .X21), (80, .X20), (88, .X19)]

def savedSlots : List (XReg × Nat) := slots.map Prod.swap

def used : List XReg := slots.map (·.2)

/-- The preparations of an unrolled multiplication, after the first one. -/
def Prep (S : SState) (off : Nat) : Prop :=
  S.sp = .ptr 0 0 ∧
  (∀ r ∈ calleeRegs, S.reg r = some (.reg r)) ∧
  S.reg .X0 = some (.ptr 0 8) ∧ S.reg .X1 = some (.ptr 0 32) ∧
  S.reg .X2 = some (.bin .add .W64 (.reg .X20) (.lit off)) ∧
  (∀ w ∈ S.mem, w.r = 0 ∧ 32 ≤ w.off ∧ w.off + w.n ≤ 64) ∧
  (∀ j < 8, findWrite 0 (32 + j) S.mem = some (.load 0 8 8, j)) ∧
  (∀ j < 8, findWrite 0 (40 + j) S.mem = some (.load 0 16 8, j)) ∧
  (∀ j < 8, findWrite 0 (48 + j) S.mem = some (.load 0 24 8, j))

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 frameS
sym_block run_b2 := exec b2 frameS
sym_block run_b3 := exec b3 frameS
sym_block run_b4 := exec b4 frameS
sym_block run_b5 := exec b5 frameS
sym_block run_b6 := exec b6 exitS

public theorem entry_frame : (∀ p ∈ slots, p.1 + 8 ≤ 96 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 96) ∧
    (∀ r ∈ calleeRegs, inSlots slots r = false → (after b0 entryS).reg r = some (.reg r)) ∧
    (∀ j < 8, findWrite 0 (32 + j) (after b0 entryS).mem = some (.lit 1, j)) ∧
    (∀ j < 8, findWrite 0 (40 + j) (after b0 entryS).mem = some (.lit 0, j)) ∧
    (∀ j < 8, findWrite 0 (48 + j) (after b0 entryS).mem = some (.lit 0, j)) := by
  native_decide

public theorem scratch_before_slots : ∀ p ∈ slots, 64 ≤ p.1 ∧ p.1 + 8 ≤ 96 := by native_decide

public theorem prep1 : Prep (after b1 frameS) 24 := by unfold Prep; native_decide
public theorem prep3 : Prep (after b3 frameS) 48 := by unfold Prep; native_decide
public theorem prep5 : Prep (after b5 frameS) 72 := by unfold Prep; native_decide

public theorem exit_facts : Field.restores savedSlots used (after b6 exitS) = true ∧
    (∀ w ∈ (after b6 exitS).mem, w.r = 1 ∧ w.off + w.n ≤ 24) ∧
    (∀ j < 8, findWrite 1 (0 + j) (after b6 exitS).mem = some (.load 0 8 8, j)) ∧
    (∀ j < 8, findWrite 1 (8 + j) (after b6 exitS).mem = some (.load 0 16 8, j)) ∧
    (∀ j < 8, findWrite 1 (16 + j) (after b6 exitS).mem = some (.load 0 24 8, j)) := by
  native_decide

end NativeRustcVmArm.Arrays.ProdE
