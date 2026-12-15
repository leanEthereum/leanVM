module

public import NativeRustcVmArm.Arrays.Dot.Frame
public import Bridge.NativeRustcVmArm.Code.Vm.Dot
public meta import Bridge.NativeRustcVmArm.Code.Vm.Dot
public meta import NativeRustcVmArm.Arrays.Common

namespace NativeRustcVmArm.Arrays.Dot

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Dot

@[expose] public section

abbrev entryS : SState := init [(96, true)] (.ptr 0 96)
abbrev loopS : SState := init [(96, true)] (.ptr 0 0)
abbrev exitS : SState := init [(96, true), (24, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

-- Saved words start immediately after the multiplication result at [sp+8, sp+32).
def slots : List (Nat × XReg) :=
  [(32, .X30), (40, .X25), (48, .X24), (56, .X23), (64, .X22), (72, .X21), (80, .X20), (88, .X19)]

def savedSlots : List (XReg × Nat) := slots.map Prod.swap

def used : List XReg := slots.map (·.2)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b2 := exec b2 loopS
sym_block run_b3 := exec b3 loopS
sym_block run_b4 := exec b4 loopS
sym_block run_b5 := exec b5 loopS
sym_block run_b6 := exec b6 exitS

public theorem entry_frame : (∀ p ∈ slots, p.1 + 8 ≤ 96 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 96) ∧
    (∀ r ∈ calleeRegs, inSlots slots r = false → (after b0 entryS).reg r = some (.reg r)) := by
  decide +kernel

public theorem scratch_before_slots : ∀ p ∈ slots, 32 ≤ p.1 ∧ p.1 + 8 ≤ 96 := by decide +kernel

public theorem exit_facts : Field.restores savedSlots used (after b6 exitS) = true ∧
    (∀ w ∈ (after b6 exitS).mem, w.r = 1 ∧ w.off + w.n ≤ 24) ∧
    (∀ j < 8, findWrite 1 j (after b6 exitS).mem = some (.reg .X23, j)) ∧
    (∀ j < 8, findWrite 1 (8 + j) (after b6 exitS).mem = some (.reg .X24, j)) ∧
    (∀ j < 8, findWrite 1 (16 + j) (after b6 exitS).mem = some (.reg .X25, j)) := by
  decide +kernel

end NativeRustcVmArm.Arrays.Dot
