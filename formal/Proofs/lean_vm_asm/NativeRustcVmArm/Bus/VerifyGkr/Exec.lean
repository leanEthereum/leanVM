module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyGkrGrandProducts
public meta import Bridge.NativeRustcVmArm.Code.Vm.VerifyGkrGrandProducts

/-!
# `verify_gkr_grand_products`'s blocks, run by the symbolic executor

`entryS`, at the entry: region 0 the 128-byte frame below SP. `frS`, in the frame (SP its base).
`frP`: region 1 the `GkrStateW` at X20 (`b4`). `frO`: region 1 the `Option<EW>` at X19 (payload
and return blocks).
-/

namespace NativeRustcVmArm.Bus.VerifyGkr

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyGkrGrandProducts

@[expose] public section

/-- At the entry: the frame (region 0) below SP. -/
def entryS : SState := init [(128, true)] (.ptr 0 128)

/-- In the frame: region 0 at SP. -/
def frS : SState := init [(128, true)] (.ptr 0 0)

/-- In the frame, region 1 the `GkrStateW` at X20. -/
def frP : SState := init [(128, true), (1592, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]

/-- In the frame, region 1 the `Option<EW>` at X19. -/
def frO : SState := init [(128, true), (32, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 frS
sym_block run_b2 := exec b2 frS
sym_block run_b3 := exec b3 frS
sym_block run_b4 := exec b4 frP
sym_block run_b5 := exec b5 frS
sym_block run_b6 := exec b6 frO
sym_block run_b7 := exec b7 frO
sym_block run_b8 := exec b8 frO

end NativeRustcVmArm.Bus.VerifyGkr
