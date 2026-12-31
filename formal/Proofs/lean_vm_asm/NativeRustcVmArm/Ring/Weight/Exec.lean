module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.RingWeight
public meta import Bridge.NativeRustcVmArm.Code.Vm.RingWeight
public import NativeRustcVmArm.Arrays.Common
public meta import NativeRustcVmArm.Arrays.Common

/-! Symbolic blocks of `ring_weight`. The powers and the right-hand point are accessed in
24-byte windows. A product iteration also accesses the fixed scratch area above the powers. -/

namespace NativeRustcVmArm.Ring.Weight

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.RingWeight NativeRustcVmArm.Arrays

@[expose] public section

def entryS : SState := init [(1088, true)] (.ptr 0 1088)
def frameS : SState := init [(1088, true)] (.ptr 0 0)
def regsS : SState := init [] .sp
def copyS : SState := init [(24, false), (24, false)] .sp [(.X8, .ptr 0 0), (.X24, .ptr 1 0)]
def coefS (r : XReg) : SState :=
  init [(1088, true), (24, false)] (.ptr 0 0) [] [] [] [(.bin .add .W64 (.reg .X20) (.reg r), 1, 0)]
def sumS : SState :=
  init [(24, false)] .sp [] [] [] [(.bin .add .W64 (.reg .X20) (.reg .X8), 0, 0)]
def prodS : SState :=
  init [(80, true), (24, false), (24, false)] (.ptr 0 (-912)) [(.X22, .ptr 1 0), (.X29, .ptr 2 0)]
def sqRetS (r : XReg) : SState :=
  init [(80, true), (24, false)] (.ptr 0 (-912)) [(r, .ptr 1 0)]
def exitS : SState := init [(1088, true), (32, false)] (.ptr 0 0) [] [] [] [(.load 0 8 8, 1, 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 regsS
sym_block run_b2 := exec b2 frameS
sym_block run_b3 := exec b3 copyS
sym_block run_b4 := exec b4 frameS
sym_block run_b5 := exec b5 regsS
sym_block run_b6 := exec b6 (coefS .X28)
-- The first scratch limb is at SP + 904. Load it in the frame before using the aligned
-- region at SP + 912, which is disjoint from even the last power slot.
sym_block run_b7_first := exec (b7.take 2) frameS
sym_block run_b7_rest := exec (b7.drop 2) prodS
sym_block run_b8 := exec b8 regsS
sym_block run_b9 := exec b9 frameS
sym_block run_b10 := exec b10 frameS
sym_block run_b11 := exec b11 (sqRetS .X22)
sym_block run_b12 := exec b12 regsS
sym_block run_b13 := exec b13 regsS
sym_block run_b14 := exec b14 (coefS .X22)
sym_block run_b15 := exec b15 frameS
sym_block run_b16 := exec b16 (sqRetS .X21)
sym_block run_b17 := exec b17 regsS
sym_block run_b18 := exec b18 regsS
sym_block run_b19 := exec b19 regsS
sym_block run_b20 := exec b20 sumS
sym_block run_b21 := exec b21 exitS

end NativeRustcVmArm.Ring.Weight
