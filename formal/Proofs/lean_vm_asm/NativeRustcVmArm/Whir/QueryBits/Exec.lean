module

public import NativeRustcVmArm.Whir.Common
public import Bridge.NativeRustcVmArm.Code.Vm.QueryBits
public meta import Bridge.NativeRustcVmArm.Code.Vm.QueryBits
public meta import NativeRustcVmArm.Whir.Common

/-!
# `query_bits`'s blocks, run by the symbolic executor

The challenge is a read-only 24-byte region at X0. Each path selects a 64-bit window and masks it.
-/

namespace NativeRustcVmArm.Whir.QueryBits

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.QueryBits

@[expose] public section

/-- The 192-bit challenge is passed by reference. -/
def entryS : SState := init [(24, false)] .sp [(.X0, .ptr 0 0)]

def s1 : SState := after b0 entryS
def s2 : SState := after b1 s1
def s4 : SState := s2
def s5 : SState := after b4 s4
def s7 : SState := after b6 s5
def s10 : SState := after b9 s7

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 s1
sym_block run_b2 := exec b2 s2
sym_block run_b3 := exec b3 s1
sym_block run_b4 := exec b4 s4
sym_block run_b5 := exec b5 s5
sym_block run_b6 := exec b6 s5
sym_block run_b7 := exec b7 s7
sym_block run_b8a := exec b8 (after b5 s5)
sym_block run_b8b := exec b8 (after b7 s7)
sym_block run_b9 := exec b9 s7
sym_block run_b10 := exec b10 s10
sym_block run_b11 := exec b11 s10

end NativeRustcVmArm.Whir.QueryBits
