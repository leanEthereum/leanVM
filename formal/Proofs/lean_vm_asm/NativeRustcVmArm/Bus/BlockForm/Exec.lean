module

public import Bridge.NativeRustcVmArm.Code.Vm.Names
public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.BlockForm
import NativeRustcVm.Layout.Rep
public meta import Bridge.NativeRustcVmArm.Code.Vm.BlockForm

/-!
# `block_form`'s blocks, run by the symbolic executor

The prologue uses two copies to initialize the constant term; the loop stages each EW or zero
in the first 24 bytes of the frame before calling `FormBuf::add_scaled`.
-/

namespace NativeRustcVmArm.Bus.BlockForm

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.BlockForm
open NativeRustcVm.Layout (formBufBytes)

@[expose] public section


/-- The 96-byte frame below the entry stack pointer. -/
def s0 : SState := init [(96, true)] (.ptr 0 96)
/-- The output buffer and the live frame. -/
def s1 : SState := init [(96, true), (lit% formBufBytes, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]
def s2 : SState := s1
/-- The bounded tuple index addresses the `TUPLES` region. -/
def s3 : SState := init [(2288, false)] .sp [] [(NativeRustcVmArm.Vm.Symbols.rodata9Label, 0)] [(.reg .X22, 143)]
def sR : SState := init [] .sp
def s6 : SState := init [(96, true), (24, false)] (.ptr 0 0) [(.X21, .ptr 1 0)]
def sF : SState := init [(96, true)] (.ptr 0 0)

end

set_option Elab.async false

sym_block run_b0 := exec b0 s0
sym_block run_b1 := exec b1 s1
sym_block run_b2 := exec b2 s2
sym_block run_b3 := exec b3 s3
sym_block run_b5 := exec b5 sR
sym_block run_b6 := exec b6 s6
sym_block run_b7 := exec b7 sR
sym_block run_b8 := exec b8 sR
sym_block run_b9 := exec b9 sR
sym_block run_b10 := exec b10 sR
sym_block run_b11 := exec b11 sR
sym_block run_b12 := exec b12 sF
sym_block run_b13 := exec b13 sF

end NativeRustcVmArm.Bus.BlockForm
