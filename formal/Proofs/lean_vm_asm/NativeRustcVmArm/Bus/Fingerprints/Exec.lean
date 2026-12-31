module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.Fingerprints
public meta import Bridge.NativeRustcVmArm.Code.Vm.Fingerprints

namespace NativeRustcVmArm.Bus.Fingerprints

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Fingerprints

@[expose] public section

/-- A frame and one memory operand. The input operands need not be disjoint. -/
def argS (r : XReg) (n : Nat) : SState :=
  init [(560, true), (n, false)] (.ptr 0 0) [(r, .ptr 1 0)]

/-- The frame with the four stack arguments above it. -/
def stackS : SState := init [(592, true)] (.ptr 0 0)

end

set_option Elab.async false

sym_block run_prologue := exec (b0.take 8) (init [(560, true)] (.ptr 0 560))
sym_block run_stackMoves := exec ((b0.drop 8).take 6) stackS
sym_block run_pcWords := exec ((b0.drop 14).take 2) (argS .X8 24)
sym_block run_stackArgs := exec ((b0.drop 16).take 2) stackS
sym_block run_stateRest := exec (b0.drop 18) (init [(560, true)] (.ptr 0 0))
sym_block run_inTail := exec (b1.take 12) (argS .X25 72)
sym_block run_inIndex := exec ((b1.drop 12).take 6) (argS .X26 24)
sym_block run_inCountPair := exec ((b1.drop 18).take 2) (argS .X29 24)
sym_block run_inHead := exec ((b1.drop 20).take 1) (argS .X25 72)
sym_block run_inCountRest := exec (b1.drop 21) (argS .X29 24)
sym_block run_memTail := exec (b2.take 12) (argS .X23 72)
sym_block run_memIndex := exec ((b2.drop 12).take 6) (argS .X24 24)
sym_block run_memCountPair := exec ((b2.drop 18).take 2) (argS .X28 24)
sym_block run_memHead := exec ((b2.drop 20).take 1) (argS .X23 72)
sym_block run_memCountRest := exec (b2.drop 21) (argS .X28 24)
sym_block run_bcIndex := exec (b3.take 11) (argS .X22 24)
sym_block run_bcCount := exec (b3.drop 11) (argS .X27 24)
sym_block run_share := exec (b4.take 4) (argS .X20 24)
sym_block run_exit := exec (b4.drop 4) (argS .X19 96)

end NativeRustcVmArm.Bus.Fingerprints
