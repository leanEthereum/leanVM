module

public import NativeRustcVmArm.Arrays.PaddingWeight.Frame
public import Bridge.NativeRustcVmArm.Code.Vm.PaddingWeight
public meta import Bridge.NativeRustcVmArm.Code.Vm.PaddingWeight
public meta import NativeRustcVmArm.Arrays.Common

namespace NativeRustcVmArm.Arrays.PaddingWeight

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.PaddingWeight

@[expose] public section

abbrev entryS : SState := init [(192, true)] (.ptr 0 192)
abbrev frameS : SState := init [(192, true)] (.ptr 0 0)
abbrev loadS : SState := init [(192, true), (24, false)] (.ptr 0 0) [(.X22, .ptr 1 0)]
abbrev regsS : SState := init [] .sp

def slots : List (Nat × XReg) :=
  [(96, .X30), (112, .X28), (120, .X27), (128, .X26), (136, .X25), (144, .X24), (152, .X23),
    (160, .X22), (168, .X21), (176, .X20), (184, .X19)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 regsS
sym_block run_b2 := exec b2 loadS
sym_block run_b3 := exec b3 frameS
sym_block run_b4 := exec b4 frameS
sym_block run_b5 := exec b5 frameS
sym_block run_b6 := exec b6 frameS

public theorem slots_bounds : ∀ q ∈ slots, 96 ≤ q.1 ∧ q.1 + 8 ≤ 192 := by decide +kernel

end NativeRustcVmArm.Arrays.PaddingWeight
