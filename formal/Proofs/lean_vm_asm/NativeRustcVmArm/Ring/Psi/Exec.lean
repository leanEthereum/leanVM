module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.RingPsi
public meta import Bridge.NativeRustcVmArm.Code.Vm.RingPsi

/-!
# `ring_psi`'s concrete blocks

The frame holds the saved registers and a 24-byte temporary at offset 8.
Even blocks set up a multiplication; odd blocks copy the current power to
the temporary before squaring it back into the by-value input slot.
-/

namespace NativeRustcVmArm.Ring.Psi

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.RingPsi

@[expose] public section

def entryS : SState := init [(112, true)] (.ptr 0 112)

def midS : SState :=
  init [(112, true), (24, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]

def exitS : SState :=
  init [(112, true), (24, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 midS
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
sym_block run_b16 := exec b16 exitS

end NativeRustcVmArm.Ring.Psi
