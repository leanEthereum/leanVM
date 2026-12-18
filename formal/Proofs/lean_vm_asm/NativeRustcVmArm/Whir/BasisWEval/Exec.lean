module

public import NativeRustcVmArm.Whir.Common
public import Bridge.NativeRustcVmArm.Code.Vm.BasisWEval
public meta import Bridge.NativeRustcVmArm.Code.Vm.BasisWEval
public meta import NativeRustcVmArm.Whir.Common

/-! Symbolic block certificates for the v8 cubic `BasisW::eval` routine. -/

namespace NativeRustcVmArm.Whir.BasisWEval

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.BasisWEval

@[expose] public section

abbrev entryS : SState := init [(320, true), (56, false)] (.ptr 0 320) [(.X1, .ptr 1 0)]
abbrev regsS : SState := init [] .sp
abbrev frameS : SState := init [(320, true)] (.ptr 0 0)
abbrev scaleS (r : XReg) : SState := init [(320, true), (24, false)] (.ptr 0 0) [(r, .ptr 1 0)]
abbrev basisRead (o : Nat) : SState :=
  init [(320, true), (56, false), (8, false)] (.ptr 0 0) [(.X22, .ptr 1 0)] [] []
    [(.load 1 o 8, 2, 0)]
abbrev colS : SState := init [(904, false)] .sp [(.X20, .ptr 0 16)]
abbrev placeSym : Sym :=
  .bin .add .W64 (.bin .mul .W64 (.reg .X8) (.lit 24)) (.bin .add .W64 (.reg .X23) (.lit 128))
abbrev placeS : SState := init [(24, false)] .sp [] [] [] [(placeSym, 0, 0)]
abbrev cwS : SState :=
  init [(320, true), (904, false), (24, false), (24, false)] (.ptr 0 0)
    [(.X20, .ptr 1 16), (.X8, .ptr 2 0), (.X23, .ptr 3 0)]
abbrev mulColS : SState := init [(320, true)] (.ptr 0 0) [(.X19, .ptr 0 72)]
abbrev outS : SState := init [(320, true), (32, false)] (.ptr 0 0) [] [] [] [(.load 0 8 8, 1, 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 regsS
sym_block run_b2 := exec b2 (scaleS .X19)
sym_block run_b3 := exec b3 frameS
sym_block run_b4 := exec b4 (basisRead 32)
sym_block run_b5 := exec b5 frameS
sym_block run_b6 := exec b6 frameS
sym_block run_b7 := exec b7 (basisRead 40)
sym_block run_b8 := exec b8 frameS
sym_block run_b9 := exec b9 regsS
sym_block run_b10 := exec b10 colS
sym_block run_b11 := exec b11 placeS
sym_block run_b12 := exec b12 regsS
sym_block run_b13 := exec b13 (scaleS .X24)
sym_block run_b14 := exec b14 frameS
sym_block run_b15 := exec b15 cwS
sym_block run_b16 := exec b16 frameS
sym_block run_b17 := exec b17 mulColS
sym_block run_b18 := exec b18 frameS
sym_block run_b20 := exec b20 frameS
sym_block run_b21 := exec b21 regsS
sym_block run_b22 := exec b22 (scaleS .X24)
sym_block run_b23 := exec b23 frameS
sym_block run_b24 := exec b24 (basisRead 48)
sym_block run_b25 := exec b25 frameS
sym_block run_b26 := exec b26 outS
sym_block run_b27 := exec b27 (after b26 outS)

end NativeRustcVmArm.Whir.BasisWEval
