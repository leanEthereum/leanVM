module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.States
public meta import NativeRustcVmArm.KeccakGkr.KeccakOpen.States
public import NativeRustcVmArm.Code.Vm.KeccakOpen
public meta import NativeRustcVmArm.Code.Vm.KeccakOpen

/-!
# `keccak_open`'s blocks, run by the symbolic executor (rounds 0 and 1)
-/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.KeccakOpen

set_option Elab.async false

sym_block run_b5 := exec b5 (pS kF)
sym_block run_b6 := exec b6 (pS kO)
sym_block run_b7 := exec b7 (pS kM)
sym_block run_b8 := exec b8 (pS kM)
sym_block run_b9 := exec b9 (loS .X26 .X27 .X28)
sym_block run_b10 := exec b10 (lstS .X23 .X19)
sym_block run_b11 := exec b11 (pS kO)
sym_block run_b12 := exec b12 (pS kF)
sym_block run_b13 := exec b13 (pS kF)
sym_block run_b14 := exec b14 (pS kO)
sym_block run_b15 := exec b15 (pS kM)
sym_block run_b16 := exec b16 (pS kM)
sym_block run_b17 := exec b17 (loS .X26 .X27 .X29)
sym_block run_b18 := exec b18 (lstS .X23 .X28)
sym_block run_b19 := exec b19 (pS kO)

end NativeRustcVmArm.KeccakGkr.KeccakOpen
