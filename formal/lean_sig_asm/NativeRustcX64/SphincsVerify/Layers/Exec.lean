module

public import NativeRustcX64.SphincsVerify.Parse.State
public meta import NativeRustcX64.Code.Sphincs.SphincsVerify
public meta import NativeRustcX64.SphincsVerify.Parse.State

/-!
# The layers' blocks run by the executor (`b86` to `b113`, x86-64)

Every block runs in a frame state (`fS`), the callee-saved registers the block reads seeded:
RBX the seed's address (`16`) and R14 the key's (`680`) after the first call, R15 the leaf's source
(`3345`) after `wots_leaf`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify NativeRustcX64.SphincsVerifyProof.Parse

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b86 := exec b86 (fS [(.rbx, .ptr 0 16), (.r15, .ptr 0 72)])
sym_block run_b87 := exec b87 (fS [])
sym_block run_b88 := exec b88 (fS [])
sym_block run_b89 := exec b89 (fS [(.rbx, .ptr 0 16), (.r14, .ptr 0 680)])
sym_block run_b90 := exec b90 (fS [])
sym_block run_b91 := exec b91 (fS [(.r15, .ptr 0 3345)])
sym_block run_b92 := exec b92 (fS [(.rbx, .ptr 0 16), (.r14, .ptr 0 680)])
sym_block run_b93 := exec b93 (fS [])
sym_block run_b94 := exec b94 (fS [(.r15, .ptr 0 3345)])
sym_block run_b95 := exec b95 (fS [])
sym_block run_b96 := exec b96 (fS [])
sym_block run_b112 := exec b112 (fS [])
sym_block run_b97 := exec b97 (fS [])
sym_block run_b98 := exec b98 (fS [])
sym_block run_b99 := exec b99 (fS [])
sym_block run_b100 := exec b100 (fS [])
sym_block run_b101 := exec b101 (fS [])
sym_block run_b102 := exec b102 (fS [])
sym_block run_b103 := exec b103 (fS [])
sym_block run_b104 := exec b104 (fS [])
sym_block run_b105 := exec b105 (fS [])
sym_block run_b106 := exec b106 (fS [])
sym_block run_b107 := exec b107 (fS [])
sym_block run_b108 := exec b108 (fS [])
sym_block run_b109 := exec b109 (fS [])
sym_block run_b110 := exec b110 (fS [])
sym_block run_b111 := exec b111 (fS [])
sym_block run_b113 := exec b113 (fS [])

end NativeRustcX64.SphincsVerifyProof.Layers
