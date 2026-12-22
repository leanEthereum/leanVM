module

public import NativeRustcVmArm.Arrays.PaddingWeight.Frame
public import Bridge.NativeRustcVmArm.Code.Vm.IndexMleFrom
public meta import Bridge.NativeRustcVmArm.Code.Vm.IndexMleFrom
public meta import NativeRustcVmArm.Arrays.Common

namespace NativeRustcVmArm.Arrays.IndexMleFrom

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.IndexMleFrom

@[expose] public section

abbrev startS : SState := init [(24, false)] .sp [(.X0, .ptr 0 0)]
abbrev entryS : SState := init [(96, true)] (.ptr 0 96)
abbrev frameS : SState := init [(96, true)] (.ptr 0 0)
abbrev headS : SState := init [(96, true), (24, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]
abbrev writeS : SState := init [(96, true), (24, false), (24, false)] (.ptr 0 0)
  [(.X19, .ptr 1 0), (.X20, .ptr 2 0)]
abbrev regsS : SState := init [] .sp

def slots : List (Nat × XReg) := [(48, .X30), (64, .X22), (72, .X21), (80, .X20), (88, .X19)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 startS
sym_block run_b1 := exec b1 entryS
sym_block run_b2 := exec b2 headS
sym_block run_b3 := exec b3 frameS
sym_block run_b4 := exec b4 writeS
sym_block run_b5 := exec b5 regsS
sym_block run_b6 := exec b6 frameS
sym_block run_b7 := exec b7 regsS

public theorem slots_bounds : ∀ q ∈ slots, 48 ≤ q.1 ∧ q.1 + 8 ≤ 96 := by decide +kernel

end NativeRustcVmArm.Arrays.IndexMleFrom
