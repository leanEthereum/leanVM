module

public import NativeRustcX64.SphincsVerify.Layers.State
public meta import NativeRustcX64.Code.Sphincs.SphincsVerify
public meta import NativeRustcX64.SphincsVerify.Layers.State

/-!
# The layers' blocks run by the executor (`b75` to `b104`, x86-64)

Every block runs in a frame state (`fS`): the frame, the slots below it and the loader's GOT slots,
the callee-saved registers the block reads known (RBX the seed's address `40`, R14 the key's
`792`, R15 the message's `80` or the leaf's source `9209`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b75 := exec b75 (fS [(.rbx, .ptr 0 40), (.r15, .ptr 0 80)])
sym_block run_b76 := exec b76 (fS [])
sym_block run_b77 := exec b77 (fS [])
sym_block run_b78 := exec b78 (fS [(.rbx, .ptr 0 40), (.r14, .ptr 0 792)])
sym_block run_b79 := exec b79 (fS [])
sym_block run_b80 := exec b80 (fS [(.r15, .ptr 0 9209)])
sym_block run_b81 := exec b81 (fS [(.rbx, .ptr 0 40), (.r14, .ptr 0 792)])
sym_block run_b82 := exec b82 (fS [])
sym_block run_b83 := exec b83 (fS [(.r15, .ptr 0 9209)])
sym_block run_b84 := exec b84 (fS [])
sym_block run_b85 := exec b85 (fS [])
sym_block run_b86 := exec b86 (fS [])
sym_block run_b87 := exec b87 (fS [])
sym_block run_b88 := exec b88 (fS [])
sym_block run_b89 := exec b89 (fS [])
sym_block run_b90 := exec b90 (fS [])
sym_block run_b91 := exec b91 (fS [])
sym_block run_b92 := exec b92 (fS [])
sym_block run_b93 := exec b93 (fS [])
sym_block run_b94 := exec b94 (fS [])
sym_block run_b95 := exec b95 (fS [])
sym_block run_b96 := exec b96 (fS [])
sym_block run_b97 := exec b97 (fS [])
sym_block run_b98 := exec b98 (fS [])
sym_block run_b99 := exec b99 (fS [])
sym_block run_b100 := exec b100 (fS [])
sym_block run_b101 := exec b101 (fS [])
sym_block run_b102 := exec b102 (fS [])
sym_block run_b103 := exec b103 (fS [])
sym_block run_b104 := exec b104 (fS [])

end NativeRustcX64.SphincsVerifyProof.Layers
