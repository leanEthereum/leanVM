module

public import NativeRustcVmArm.Whir.Common
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyStackedOpening
import NativeRustcVm.Layout.Rep
public meta import Bridge.NativeRustcVmArm.Code.Vm.VerifyStackedOpening
public meta import NativeRustcVmArm.Whir.Common

/-!
# `verify_stacked_opening`'s blocks, run by the symbolic executor

Each run starts where a block follows a call or a branch, from a literal state naming the regions
it touches: the 608-byte frame below SP (region 0 where present), the claims' count word
(`entryS`), the layout with an index bound on three times a column (`placeS`), a column claim
(`claimS`), a scale (`scaleS`), the scales' count word (`scS`), and the layout's head (`ladS`).
`regS` is the state for blocks that access only registers.
-/

namespace NativeRustcVmArm.Whir.VerifyStackedOpening

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyStackedOpening
open NativeRustcVm.Layout (layoutBytes columnCountW)

@[expose] public section

/-- Three times register `r`: a column's placement word index. -/
def t3 (r : XReg) : Sym := .bin .add .W64 (.reg r) (.un (.shift .LSL 1) .W64 (.reg r))

/-- The entry: the frame, the claims' count word at X5. -/
def entryS : SState := init [(608, true), (8, false)] (.ptr 0 608) [(.X5, .ptr 1 0)]
/-- Registers only. -/
def regS : SState := init [] .sp
/-- `b2`: the layout at X9 − 128, a column below `262` in X12. -/
def placeS : SState := init [(lit% layoutBytes, false)] .sp [(.X9, .ptr 0 128)] []
    [(t3 .X12, lit% (3 * columnCountW - 2))]
/-- `b23`: the layout at X22 − 128, a column below `262` in X8. -/
def place2S : SState := init [(lit% layoutBytes, false)] .sp [(.X22, .ptr 0 128)] []
    [(t3 .X8, lit% (3 * columnCountW - 2))]
/-- `b3`: the claim at X10. -/
def claimS : SState := init [(904, false)] .sp [(.X10, .ptr 0 0)]
/-- `b22`: the claim at X28. -/
def claim2S : SState := init [(904, false)] .sp [(.X28, .ptr 0 0)]
/-- The frame alone. -/
def frameS : SState := init [(608, true)] (.ptr 0 0)
/-- `b11`, `b12`: the frame and the scales' count word at X26. -/
def scS : SState := init [(608, true), (8, false)] (.ptr 0 0) [(.X26, .ptr 1 0)]
/-- `b13`: the first scale at X20. -/
def scaleS : SState := init [(608, true), (24, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]
/-- `b25`, `b28`: the current scale at X27. -/
def scale2S : SState := init [(608, true), (24, false)] (.ptr 0 0) [(.X27, .ptr 1 0)]
/-- `b31`: the frame and the layout's head at X23. -/
def ladS : SState := init [(608, true), (24, false)] (.ptr 0 0) [(.X23, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 regS
sym_block run_b2 := exec b2 placeS
sym_block run_b3 := exec b3 claimS
sym_block run_b4 := exec b4 regS
sym_block run_b5 := exec b5 regS
sym_block run_b6 := exec b6 frameS
sym_block run_b7 := exec b7 regS
sym_block run_b9 := exec b9 frameS
sym_block run_b10 := exec b10 regS
sym_block run_b11 := exec b11 scS
sym_block run_b12 := exec b12 scS
sym_block run_b13 := exec b13 scaleS
sym_block run_b15 := exec b15 frameS
sym_block run_b16 := exec b16 frameS
sym_block run_b17 := exec b17 frameS
sym_block run_b19 := exec b19 frameS
sym_block run_b20 := exec b20 frameS
sym_block run_b21 := exec b21 regS
sym_block run_b22 := exec b22 claim2S
sym_block run_b23 := exec b23 place2S
sym_block run_b24 := exec b24 regS
sym_block run_b25 := exec b25 scale2S
sym_block run_b26 := exec b26 frameS
sym_block run_b27 := exec b27 regS
sym_block run_b28 := exec b28 scale2S
sym_block run_b30 := exec b30 frameS
sym_block run_b31 := exec b31 ladS
sym_block run_b32 := exec b32 frameS
sym_block run_b33 := exec b33 frameS
sym_block run_b34 := exec b34 frameS
sym_block run_b36 := exec b36 regS
sym_block run_b37 := exec b37 regS
sym_block run_b38 := exec b38 frameS

end NativeRustcVmArm.Whir.VerifyStackedOpening
