module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.BytecodeShare
public meta import Bridge.NativeRustcVmArm.Code.Vm.BytecodeShare

namespace NativeRustcVmArm.Bus.BytecodeShare

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.BytecodeShare

@[expose] public section

def entryS : SState := init [(672, true)] (.ptr 0 672)
def frS : SState := init [(672, true)] (.ptr 0 0)
def frCopy : SState :=
  init [(672, true), (24, false), (24, false)] (.ptr 0 0)
    [(.X22, .ptr 1 0), (.X20, .ptr 2 0)]
def frEnd : SState :=
  init [(672, true), (64, false), (96, false)] (.ptr 0 0)
    [(.X19, .ptr 1 0), (.X9, .ptr 2 0), (.X25, .ptr 0 24)]
def frNone : SState := init [(672, true), (64, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 frS
sym_block run_b2 := exec b2 frS
sym_block run_b3 := exec b3 frS
sym_block run_b4 := exec b4 frS
sym_block run_b5 := exec b5 frS
sym_block run_b6 := exec b6 frS
sym_block run_b7 := exec b7 frS
sym_block run_b8 := exec b8 frS
sym_block run_b9 := exec b9 frS
sym_block run_b10 := exec b10 frS
sym_block run_b11 := exec b11 frS
sym_block run_b12 := exec b12 frS
sym_block run_b13 := exec b13 frS
sym_block run_b14 := exec b14 frS
sym_block run_b15 := exec b15 frS
sym_block run_b16 := exec b16 frCopy
sym_block run_b17 := exec b17 frEnd
sym_block run_b18 := exec b18 frNone
sym_block run_b19 := exec b19 frS

end NativeRustcVmArm.Bus.BytecodeShare
