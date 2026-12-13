module

public import NativeRustcX64.SphincsVerify.Parse.Env
public meta import Bridge.NativeRustcX64.Code.Sphincs.SphincsVerify
public meta import NativeRustcX64.SphincsVerify.Parse.State

/-!
# The parse's blocks run by the executor (`b0` to `b27`, x86-64)

`b0` the prologue, `b1` to `b4` one turn of the 16-opening loop, `b5` the scratch's `memset`, `b6` to
`b11` layer 0, `b12` to `b17` layer 1, `b18` to `b22` layer 2, `b23` to `b27` the assembly of the
parsed signature and the `H_msg` input. Blocks that read from `sigPtr` (RBP) run in `fSig`, the
last (`b27`) in `fMsg`, pure frame blocks in `fS`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Parse

open NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 openS
sym_block run_b2 := exec b2 (fS [(.r14, .ptr 0 120), (.r12, .ptr 0 8696), (.rbx, .label "memcpy")])
sym_block run_b3 := exec b3 (fS [(.r14, .ptr 0 120), (.rbx, .label "memcpy")])
sym_block run_b4 := exec b4 (init [])
sym_block run_b5 := exec b5 (fS [])
sym_block run_b6 := exec b6 (fSig [])
sym_block run_b7 := exec b7 (fSig [(.rbx, .ptr 0 1352), (.r15, .label "memcpy")])
sym_block run_b8 := exec b8 (fS [(.r13, .ptr 0 7400), (.r15, .label "memcpy")])
sym_block run_b9 := exec b9 (fS [(.rbx, .ptr 0 6752), (.r15, .label "memcpy")])
sym_block run_b10 := exec b10 (fS [(.r14, .ptr 0 5168), (.r15, .label "memcpy")])
sym_block run_b11 := exec b11 (fS [(.rbx, .ptr 0 8048), (.r15, .label "memcpy")])
sym_block run_b12 := exec b12 (fSig [(.r15, .label "memcpy")])
sym_block run_b13 := exec b13 (fSig [(.r13, .ptr 0 7400), (.r14, .ptr 0 1352), (.r15, .label "memcpy")])
sym_block run_b14 := exec b14 (fS [(.r13, .ptr 0 7400), (.r15, .label "memcpy")])
sym_block run_b15 := exec b15 (fS [(.r14, .ptr 0 6752), (.r15, .label "memcpy")])
sym_block run_b16 := exec b16 (fS [(.rbx, .ptr 0 8048), (.r13, .ptr 0 5168), (.r15, .label "memcpy")])
sym_block run_b17 := exec b17 (fS [(.rbx, .ptr 0 8048), (.r15, .label "memcpy")])
sym_block run_b18 := exec b18 (fSig [(.r15, .label "memcpy")])
sym_block run_b19 := exec b19 (fSig [(.rbx, .ptr 0 1352), (.r15, .label "memcpy")])
sym_block run_b20 := exec b20 (fS [(.r13, .ptr 0 7400), (.r15, .label "memcpy")])
sym_block run_b21 := exec b21 (fS [(.rbx, .ptr 0 6752), (.r15, .label "memcpy")])
sym_block run_b22 := exec b22 (fS [(.r13, .ptr 0 5168), (.r15, .label "memcpy")])
sym_block run_b23 := exec b23 (fSig [(.r15, .label "memcpy")])
sym_block run_b24 := exec b24 (fS [(.r15, .label "memcpy")])
sym_block run_b25 := exec b25 (fS [(.r15, .label "memcpy")])
sym_block run_b26 := exec b26 (fS [(.r15, .label "memcpy")])
sym_block run_b27 := exec b27 (fMsg [(.r15, .label "memcpy")])

end NativeRustcX64.SphincsVerifyProof.Parse
