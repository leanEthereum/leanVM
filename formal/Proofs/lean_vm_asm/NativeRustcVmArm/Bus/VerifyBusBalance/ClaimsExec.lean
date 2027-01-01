module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyBusBalance
import NativeRustcVm.Bus.Rep
public meta import Bridge.NativeRustcVmArm.Code.Vm.VerifyBusBalance

/-! Symbolic execution of the memory claims, the bytecode value and point, and the index phases. -/

namespace NativeRustcVmArm.Bus.VerifyBusBalance.ClaimsExec

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeRustcVm.Bus (busBytes)

@[expose] public section

abbrev localS : SState := init [(7088, true)] (.ptr 0 0)
abbrev claimS : SState := init [(7088, true), (144648, false)] (.ptr 0 0) [(.X25, .ptr 1 0)]
abbrev pointS : SState := init [(7088, true)] (.ptr 0 0) [(.X23, .ptr 0 3456)]
abbrev busS : SState := init [(7088, true), (lit% busBytes, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b22 := exec b22 localS
sym_block run_b23 := exec b23 localS
sym_block run_b24 := exec b24 localS
sym_block run_b25 := exec b25 localS
sym_block run_b26 := exec b26 localS
sym_block run_b27 := exec b27 localS
sym_block run_b28 := exec b28 localS
sym_block run_b29 := exec b29 claimS
sym_block run_b30 := exec b30 localS
sym_block run_b31 := exec b31 localS
sym_block run_b32 := exec b32 localS
sym_block run_b33 := exec b33 localS
sym_block run_b34 := exec b34 localS
sym_block run_b35 := exec b35 localS
sym_block run_b36 := exec b36 localS
sym_block run_b37 := exec b37 localS
sym_block run_b38 := exec b38 localS
sym_block run_b39 := exec b39 localS
sym_block run_b40 := exec b40 localS
sym_block run_b41 := exec b41 busS
sym_block run_b42 := exec b42 localS
sym_block run_b43 := exec b43 localS
sym_block run_b44 := exec b44 localS
sym_block run_b45 := exec b45 busS
sym_block run_b46 := exec b46 pointS
sym_block run_b47 := exec b47 localS
sym_block run_b48 := exec b48 localS
sym_block run_b49 := exec b49 localS
sym_block run_b50 := exec b50 localS
sym_block run_b51 := exec b51 localS
sym_block run_b52 := exec b52 localS

end NativeRustcVmArm.Bus.VerifyBusBalance.ClaimsExec
