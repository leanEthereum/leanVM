module

public import NativeRustcVmArm.Arrays.Dot.Frame
public import Bridge.NativeRustcVmArm.Code.Vm.Powers
public meta import Bridge.NativeRustcVmArm.Code.Vm.Powers
public meta import NativeRustcVmArm.Arrays.Common

namespace NativeRustcVmArm.Arrays.Powers

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Powers

@[expose] public section

abbrev entryS : SState := init [(80, true)] (.ptr 0 80)
abbrev frameS : SState := init [(80, true)] (.ptr 0 0)
abbrev storeS : SState := init [(24, false)] .sp [(.X20, .ptr 0 0)]
abbrev regsS : SState := init [] .sp

def slots : List (Nat × XReg) := [(48, .X30), (56, .X21), (64, .X20), (72, .X19)]

-- Prepare the pointers and load the power, then store one entry and call `EW::mul`.
def b2a : List Directive := b2.take 6

def b2b : List Directive := b2.drop 6

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b2a := exec b2a frameS
sym_block run_b2b := exec b2b storeS
sym_block run_b3 := exec b3 frameS
sym_block run_b4 := exec b4 frameS

public theorem entry_frame : (∀ p ∈ slots, p.1 + 8 ≤ 80 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 80) ∧
    (∀ r ∈ calleeRegs, inSlots slots r = false → (after b0 entryS).reg r = some (.reg r)) ∧
    (∀ j < 8, findWrite 0 (0 + j) (after b0 entryS).mem = some (.lit 1, j)) ∧
    (∀ j < 8, findWrite 0 (8 + j) (after b0 entryS).mem = some (.lit 0, j)) ∧
    (∀ j < 8, findWrite 0 (16 + j) (after b0 entryS).mem = some (.lit 0, j)) := by
  decide +kernel

public theorem scratch_before_slots : ∀ p ∈ slots, 48 ≤ p.1 ∧ p.1 + 8 ≤ 80 := by decide +kernel

public theorem store_facts :
    keepsAll storeS { after b2b storeS with mem := [] }
      (calleeRegs.filter fun r ↦ !inSlots slots r) = true ∧
    (∀ w ∈ (after b2b storeS).mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    (∀ j < 8, findWrite 0 (0 + j) (after b2b storeS).mem = some (.reg .X8, j)) ∧
    (∀ j < 8, findWrite 0 (8 + j) (after b2b storeS).mem = some (.reg .X9, j)) ∧
    (∀ j < 8, findWrite 0 (16 + j) (after b2b storeS).mem = some (.reg .X10, j)) := by
  decide +kernel

public theorem advance_facts :
    (∀ r ∈ calleeRegs, inSlots slots r = false → (after b3 frameS).reg r = some (.reg r)) ∧
    (∀ w ∈ (after b3 frameS).mem, w.r = 0 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 24) ∧
    (∀ j < 8, findWrite 0 (0 + j) (after b3 frameS).mem = some (.load 0 24 8, j)) ∧
    (∀ j < 8, findWrite 0 (8 + j) (after b3 frameS).mem = some (.load 0 32 8, j)) ∧
    (∀ j < 8, findWrite 0 (16 + j) (after b3 frameS).mem = some (.load 0 40 8, j)) := by
  decide +kernel

end NativeRustcVmArm.Arrays.Powers
