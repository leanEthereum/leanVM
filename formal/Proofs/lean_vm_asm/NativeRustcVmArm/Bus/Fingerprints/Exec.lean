module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.Fingerprints
public meta import Bridge.NativeRustcVmArm.Code.Vm.Fingerprints

namespace NativeRustcVmArm.Bus.Fingerprints

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Fingerprints

@[expose] public section

/-- A frame and one memory operand. The input operands need not be disjoint. -/
def argS (r : XReg) (n : Nat) : SState :=
  init [(400, true), (n, false)] (.ptr 0 0) [(r, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_prologue := exec (b0.take 7) (init [(400, true)] (.ptr 0 400))
sym_block run_statePair := exec ((b0.drop 7).take 5) (argS .X6 24)
sym_block run_stackArg := exec ((b0.drop 12).take 1) (init [(408, true)] (.ptr 0 0))
sym_block run_stateRest := exec (b0.drop 13) (argS .X6 24)
sym_block run_memTail := exec (b1.take 12) (argS .X24 72)
sym_block run_memIndex := exec ((b1.drop 12).take 6) (argS .X25 24)
sym_block run_memCountPair := exec ((b1.drop 18).take 2) (argS .X23 24)
sym_block run_memHead := exec ((b1.drop 20).take 1) (argS .X24 72)
sym_block run_memCountRest := exec (b1.drop 21) (argS .X23 24)
sym_block run_bcIndex := exec (b2.take 11) (argS .X22 24)
sym_block run_bcCount := exec (b2.drop 11) (argS .X26 24)
sym_block run_share := exec (b3.take 4) (argS .X20 24)
sym_block run_exit := exec (b3.drop 4) (argS .X19 72)

end NativeRustcVmArm.Bus.Fingerprints
