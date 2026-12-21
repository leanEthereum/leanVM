module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyBusBalance
public meta import Bridge.NativeRustcVmArm.Code.Vm.VerifyBusBalance

/-! Symbolic execution of the memory claims and bytecode share phases. -/

namespace NativeRustcVmArm.Bus.VerifyBusBalance.ClaimsExec

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance

@[expose] public section

abbrev localS : SState := init [(7168, true)] (.ptr 0 0)
abbrev claimS : SState := init [(7168, true), (144648, false)] (.ptr 0 0) [(.X24, .ptr 1 0)]
abbrev busS : SState := init [(7168, true), (153560, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b19 := exec b19 localS
sym_block run_b20 := exec b20 localS
sym_block run_b21 := exec b21 localS
sym_block run_b22 := exec b22 localS
sym_block run_b23 := exec b23 localS
sym_block run_b24 := exec b24 localS
sym_block run_b25 := exec b25 localS
sym_block run_b26 := exec b26 claimS
sym_block run_b27 := exec b27 localS
sym_block run_b28 := exec b28 localS
sym_block run_b29 := exec b29 localS
sym_block run_b30 := exec b30 localS
sym_block run_b31 := exec b31 localS
sym_block run_b32 := exec b32 localS
sym_block run_b33 := exec b33 localS
sym_block run_b34 := exec b34 localS
sym_block run_b35 := exec b35 localS
sym_block run_b36 := exec b36 localS
sym_block run_b37 := exec b37 localS
sym_block run_b38 := exec b38 localS
sym_block run_b39 := exec b39 busS
sym_block run_b40 := exec b40 localS
sym_block run_b41 := exec b41 busS
sym_block run_b42 := exec b42 localS
sym_block run_b43 := exec b43 localS

end NativeRustcVmArm.Bus.VerifyBusBalance.ClaimsExec
