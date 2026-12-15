module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.RingTarget
public meta import Bridge.NativeRustcVmArm.Code.Vm.RingTarget

/-!
# `ring_target`'s blocks, run by the symbolic executor

- `entryS`: the 1712-byte frame.
- `psiS`: the frame and the selected element of `s`.
- `storeS`: the result of `ring_psi` at SP+1584 and the distinct image slot.
- `midT`: the frame for the eight unrolled evaluations.
- `exitT`: the frame and the result slot.
-/

namespace NativeRustcVmArm.Ring.Target

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.RingTarget

@[expose] public section

def entryS : SState := init [(1712, true)] (.ptr 0 1712)

def psiS : SState :=
  init [(1712, true), (24, false)] (.ptr 0 0) [] [] []
    [(.bin .add .W64 (.reg .X22) (.reg .X23), 1, 0)]

def storeS : SState :=
  init [(24, true), (24, false)] (.ptr 0 (-1584)) [] [] []
    [(.bin .add .W64 (.reg .X24) (.reg .X23), 1, 0)]

def midT : SState := init [(1712, true)] (.ptr 0 0)

def exitT : SState := init [(1712, true), (24, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 psiS
sym_block run_b2 := exec b2 storeS
sym_block run_b3 := exec b3 midT
sym_block run_b4 := exec b4 midT
sym_block run_b5 := exec b5 midT
sym_block run_b6 := exec b6 midT
sym_block run_b7 := exec b7 midT
sym_block run_b8 := exec b8 midT
sym_block run_b9 := exec b9 midT
sym_block run_b10 := exec b10 midT
sym_block run_b11 := exec b11 midT
sym_block run_b12 := exec b12 midT
sym_block run_b13 := exec b13 midT
sym_block run_b14 := exec b14 midT
sym_block run_b15 := exec b15 midT
sym_block run_b16 := exec b16 midT
sym_block run_b17 := exec b17 midT
sym_block run_b18 := exec b18 midT
sym_block run_b19 := exec b19 midT
sym_block run_b20 := exec b20 midT
sym_block run_b21 := exec b21 midT
sym_block run_b22 := exec b22 midT
sym_block run_b23 := exec b23 midT
sym_block run_b24 := exec b24 midT
sym_block run_b25 := exec b25 midT
sym_block run_b26 := exec b26 midT
sym_block run_b27 := exec b27 midT
sym_block run_b28 := exec b28 midT
sym_block run_b29 := exec b29 midT
sym_block run_b30 := exec b30 midT
sym_block run_b31 := exec b31 midT
sym_block run_b32 := exec b32 midT
sym_block run_b33 := exec b33 midT
sym_block run_b34 := exec b34 midT
sym_block run_b35 := exec b35 exitT

end NativeRustcVmArm.Ring.Target
