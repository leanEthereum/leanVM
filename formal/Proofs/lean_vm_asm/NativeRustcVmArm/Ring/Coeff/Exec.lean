module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.RingCoefficients
public meta import Bridge.NativeRustcVmArm.Code.Vm.RingCoefficients

/-!
# `ring_coefficients`' blocks, run by the symbolic executor

- `entryS`: the 288-byte frame before copying the fixed-size `g`.
- `midS`: the frame and the 192-byte row of `out`, centered at X20.
- `exitS`: the frame for restoring saved registers.
-/

namespace NativeRustcVmArm.Ring.Coeff

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.RingCoefficients

@[expose] public section

def entryS : SState := init [(288, true)] (.ptr 0 288)

def startS : SState := init [(288, true)] (.ptr 0 0)

def midS : SState :=
  init [(288, true), (192, false)] (.ptr 0 0) [(.X20, .ptr 1 96), (.X21, .ptr 0 0)]

def exitS : SState := init [(288, true)] (.ptr 0 0)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 startS
sym_block run_b2 := exec b2 midS
sym_block run_b3 := exec b3 midS
sym_block run_b4 := exec b4 midS
sym_block run_b5 := exec b5 midS
sym_block run_b6 := exec b6 midS
sym_block run_b7 := exec b7 midS
sym_block run_b8 := exec b8 midS
sym_block run_b9 := exec b9 midS
sym_block run_b10 := exec b10 midS
sym_block run_b11 := exec b11 midS
sym_block run_b12 := exec b12 midS
sym_block run_b13 := exec b13 midS
sym_block run_b14 := exec b14 midS
sym_block run_b15 := exec b15 midS
sym_block run_b16 := exec b16 midS
sym_block run_b17 := exec b17 midS
sym_block run_b18 := exec b18 midS
sym_block run_b19 := exec b19 exitS

end NativeRustcVmArm.Ring.Coeff
