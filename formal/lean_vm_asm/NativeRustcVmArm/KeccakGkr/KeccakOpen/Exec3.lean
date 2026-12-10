module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.States
public meta import NativeRustcVmArm.KeccakGkr.KeccakOpen.States
public import NativeRustcVmArm.Code.Vm.KeccakOpen
public meta import NativeRustcVmArm.Code.Vm.KeccakOpen

/-!
# `keccak_open`'s blocks, run by the symbolic executor (rounds 3 to 5)
-/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.KeccakOpen

set_option Elab.async false

sym_block run_b61 := exec b61 (pS k37)
sym_block run_b62 := exec b62 (pS k37)
sym_block run_b63 := exec b63 (pS k37)
sym_block run_b64 := exec b64 (pS k37)
sym_block run_b65 := exec b65 (loS .X26 .X27 .X28)
sym_block run_b66 := exec b66 (dstS .X29 0)
sym_block run_b67 := exec b67 (pS k37)
sym_block run_b68 := exec b68 (pS k37)
sym_block run_b69 := exec b69 (pS k37)
sym_block run_b70 := exec b70 (loS .X26 .X27 .X28)
sym_block run_b71 := exec b71 (dstS .X29 1024)
sym_block run_b72 := exec b72 (pS k37)
sym_block run_b73 := exec b73 (pS k37)
sym_block run_b74 := exec b74 (pS k73)
sym_block run_b75 := exec b75 (loS .X26 .X23 .X27)
sym_block run_b76 := exec b76 (dstS .X28 2048)
sym_block run_b77 := exec b77 (pS k76)
sym_block run_b78 := exec b78 (pS k77)
sym_block run_b79 := exec b79 (pS k78)
sym_block run_b80 := exec b80 (loS .X23 .X24 .X25)
sym_block run_b81 := exec b81 (dstS .X26 3072)
sym_block run_b82 := exec b82 (pS k81)
sym_block run_b83 := exec b83 (pS k81)
sym_block run_b84 := exec b84 (pS k81)
sym_block run_b85 := exec b85 (pS k81)
sym_block run_b86 := exec b86 (loS .X23 .X24 .X25)
sym_block run_b87 := exec b87 (dstS .X26 0)
sym_block run_b88 := exec b88 (pS k81)
sym_block run_b89 := exec b89 (pS k81)
sym_block run_b90 := exec b90 (pS k81)
sym_block run_b91 := exec b91 (loS .X23 .X24 .X25)
sym_block run_b92 := exec b92 (dstS .X26 1024)
sym_block run_b93 := exec b93 (pS k81)
sym_block run_b94 := exec b94 (pS k81)
sym_block run_b95 := exec b95 (pS k94)
sym_block run_b96 := exec b96 (pS k95)
sym_block run_b97 := exec b97 lo5S
sym_block run_b98 := exec b98 st5S

end NativeRustcVmArm.KeccakGkr.KeccakOpen
