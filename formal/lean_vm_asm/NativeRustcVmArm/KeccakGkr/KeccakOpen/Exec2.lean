module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.States
public meta import NativeRustcVmArm.KeccakGkr.KeccakOpen.States
public import NativeRustcVmArm.Code.Vm.KeccakOpen
public meta import NativeRustcVmArm.Code.Vm.KeccakOpen

/-!
# `keccak_open`'s blocks, run by the symbolic executor (round 2)
-/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.KeccakOpen

set_option Elab.async false

sym_block run_b20 := exec b20 (pS kF)
sym_block run_b21 := exec b21 (pS kF)
sym_block run_b22 := exec b22 (pS k21)
sym_block run_b23 := exec b23 (pS k22)
sym_block run_b24 := exec b24 (loS .X23 .X24 .X25)
sym_block run_b25 := exec b25 (dstS .X26 0)
sym_block run_b26 := exec b26 (pS k22)
sym_block run_b27 := exec b27 (pS k22)
sym_block run_b28 := exec b28 (pS k22)
sym_block run_b29 := exec b29 (loS .X23 .X24 .X25)
sym_block run_b30 := exec b30 (dstS .X26 1024)
sym_block run_b31 := exec b31 (pS k22)
sym_block run_b32 := exec b32 (pS k31)
sym_block run_b33 := exec b33 (pS k32)
sym_block run_b34 := exec b34 (loS .X24 .X25 .X26)
sym_block run_b35 := exec b35 (dstS .X27 2048)
sym_block run_b36 := exec b36 (pS k32)
sym_block run_b37 := exec b37 (pS k36)
sym_block run_b38 := exec b38 (pS k37)
sym_block run_b39 := exec b39 (loS .X26 .X27 .X28)
sym_block run_b40 := exec b40 (dstS .X29 3072)
sym_block run_b41 := exec b41 (pS k37)
sym_block run_b42 := exec b42 (pS k37)
sym_block run_b43 := exec b43 (pS k37)
sym_block run_b44 := exec b44 (loS .X26 .X27 .X28)
sym_block run_b45 := exec b45 (dstS .X29 4096)
sym_block run_b46 := exec b46 (pS k37)
sym_block run_b47 := exec b47 (pS k37)
sym_block run_b48 := exec b48 (pS k37)
sym_block run_b49 := exec b49 (loS .X26 .X27 .X28)
sym_block run_b50 := exec b50 (dstS .X29 5120)
sym_block run_b51 := exec b51 (pS k37)
sym_block run_b52 := exec b52 (pS k37)
sym_block run_b53 := exec b53 (pS k37)
sym_block run_b54 := exec b54 (loS .X26 .X27 .X28)
sym_block run_b55 := exec b55 (dstS .X29 6144)
sym_block run_b56 := exec b56 (pS k37)
sym_block run_b57 := exec b57 (pS k37)
sym_block run_b58 := exec b58 (pS k37)
sym_block run_b59 := exec b59 (loS .X26 .X27 .X28)
sym_block run_b60 := exec b60 (dstS .X29 7168)

end NativeRustcVmArm.KeccakGkr.KeccakOpen
