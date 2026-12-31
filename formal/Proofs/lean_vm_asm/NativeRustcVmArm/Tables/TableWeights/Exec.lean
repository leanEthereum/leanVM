module

public import Bridge.NativeRustcVmArm.Code.Vm.TableWeights
public import NativeRustcVmArm.Transcript.FrameRun
public meta import Bridge.NativeRustcVmArm.Code.Vm.TableWeights
public meta import NativeRustcVmArm.Transcript.FrameRun

/-! Symbolic blocks of `table_weights`: six weights at SP+80, the product at SP+224 and
its factor at SP+248. The weights and both multiplication temporaries use 24-byte slots. -/

namespace NativeRustcVmArm.Tables.TableWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVmArm.Vm.TableWeights

@[expose] public section

abbrev F : Nat := 368
abbrev weightOff (j : Nat) : Nat := 80 + 24 * j
abbrev productOff : Nat := 224
abbrev factorOff : Nat := 248

def slots : Slots :=
  [(272, .X29), (280, .X30), (288, .X28), (296, .X27), (304, .X26), (312, .X25),
    (320, .X24), (328, .X23), (336, .X22), (344, .X21), (352, .X20), (360, .X19)]

def setupS : SState := init [(F, true), (48, false)] (.ptr 0 0) [(.X1, .ptr 1 0)]
def entryS : SState := init [(F, true), (48, false)] (.ptr 0 F) [(.X1, .ptr 1 0)]
def frameS : SState := init [(F, true)] (.ptr 0 0)
def pointS : SState := init [(F, true), (24, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]
def eqS : SState := init [(F, true), (24, false)] (.ptr 0 0) [(.X21, .ptr 1 16)]
def mulS : SState := init [(F, true)] (.ptr 0 0) [(.X19, .ptr 0 80)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 setupS
sym_block run_b2 := exec b2 eqS
sym_block run_b3 := exec b3 pointS
sym_block run_b4 := exec b4 mulS
sym_block run_b5 := exec b5 mulS
sym_block run_b6 := exec b6 mulS
sym_block run_b7 := exec b7 mulS
sym_block run_b8 := exec b8 mulS
sym_block run_b9 := exec b9 mulS
sym_block run_b10 := exec b10 pointS
sym_block run_b11 := exec b11 frameS
sym_block run_b12 := exec b12 frameS
sym_block run_b13 := exec b13 frameS

end NativeRustcVmArm.Tables.TableWeights
