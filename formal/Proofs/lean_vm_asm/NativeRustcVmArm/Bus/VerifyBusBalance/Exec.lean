module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyBusBalance
public meta import Bridge.NativeRustcVmArm.Code.Vm.VerifyBusBalance

/-!
# `verify_bus_balance`'s blocks, run by the symbolic executor

`entryS` describes the 7168-byte frame and caller layout at entry; `frS` describes
the frame after allocation. These are the layout, challenge and GKR blocks, and the exits.
-/

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance

@[expose] public section

/-- At the entry: the frame (region 0) below SP, the layout at X1. -/
def entryS : SState := init [(7168, true), (5168, false)] (.ptr 0 7168) [(.X1, .ptr 1 0)]

/-- In the frame: region 0 at SP. -/
def frS : SState := init [(7168, true)] (.ptr 0 0)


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
sym_block run_b16 := exec b16 frS
sym_block run_b17 := exec b17 frS
sym_block run_b18 := exec b18 frS
sym_block run_b55 := exec b55 frS
sym_block run_b56 := exec b56 frS

end NativeRustcVmArm.Bus.VerifyBusBalance
