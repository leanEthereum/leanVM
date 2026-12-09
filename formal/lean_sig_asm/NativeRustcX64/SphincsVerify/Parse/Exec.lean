module

public import NativeRustcX64.SphincsVerify.Parse.Env
public meta import NativeRustcX64.Code.Sphincs.SphincsVerify
public meta import NativeRustcX64.SphincsVerify.Parse.State

/-!
# The parse's blocks run by the executor (`b0` to `b33`, x86-64)

`b0` the prologue, `b1` to `b4` one turn of the 28-opening loop, `b5` to `b13` layer 0, `b14` to
`b21` layer 1, `b22` to `b28` layer 2, `b29` to `b33` the assembly of the parsed signature.
Blocks that read from `sigPtr` (R15) run in `fSig`, pure frame blocks in `fS`, and the three layers'
chain-value copy loops (`b7`, `b15`, `b23`) in `sigTurnS`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Parse

open NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 openS
sym_block run_b2 := exec b2 (fS [(.r12, .ptr 0 10112), (.rbp, .ptr 0 14508), (.rbx, .label "memcpy")])
sym_block run_b3 := exec b3 (fS [(.r12, .ptr 0 10112), (.rbx, .label "memcpy")])
sym_block run_b4 := exec b4 (init [])
sym_block run_b5 := exec b5 (fS [])
sym_block run_b6 := exec b6 (fSig [])
sym_block run_b7 := exec b7 (sigTurnS .r14 5566)
sym_block run_b8 := exec b8 (fS [])
sym_block run_b9 := exec b9 (fSig [(.r12, .ptr 0 10112), (.r14, .label "memcpy")])
sym_block run_b10 := exec b10 (fS [(.r13, .ptr 0 1976), (.r14, .label "memcpy")])
sym_block run_b11 := exec b11 (fS [(.r12, .ptr 0 24440), (.r14, .label "memcpy")])
sym_block run_b12 := exec b12 (fS [(.r13, .ptr 0 13208), (.r14, .label "memcpy")])
sym_block run_b13 := exec b13 (fS [(.r12, .ptr 0 680), (.r14, .label "memcpy")])
sym_block run_b14 := exec b14 (fSig [])
sym_block run_b15 := exec b15 (sigTurnS .rax 7010)
sym_block run_b16 := exec b16 (fS [(.r14, .label "memcpy")])
sym_block run_b17 := exec b17 (fSig [(.rbx, .ptr 0 352), (.r12, .ptr 0 10112), (.r14, .label "memcpy")])
sym_block run_b18 := exec b18 (fS [(.rbx, .ptr 0 1976), (.r14, .label "memcpy")])
sym_block run_b19 := exec b19 (fS [(.r12, .ptr 0 24440), (.r14, .label "memcpy")])
sym_block run_b20 := exec b20 (fS [(.rbx, .ptr 0 13208), (.r14, .label "memcpy")])
sym_block run_b21 := exec b21 (fS [(.r12, .ptr 0 680), (.r14, .label "memcpy")])
sym_block run_b22 := exec b22 (fSig [])
sym_block run_b23 := exec b23 (sigTurnS .rax 8454)
sym_block run_b24 := exec b24 (fS [(.r14, .label "memcpy")])
sym_block run_b25 := exec b25 (fSig [(.rbx, .ptr 0 10112), (.r14, .label "memcpy")])
sym_block run_b26 := exec b26 (fS [(.r12, .ptr 0 1976), (.r14, .label "memcpy")])
sym_block run_b27 := exec b27 (fS [(.rbx, .ptr 0 24440), (.r14, .label "memcpy")])
sym_block run_b28 := exec b28 (fS [(.r12, .ptr 0 13208), (.r14, .label "memcpy")])
sym_block run_b29 := exec b29 (fSig [(.r14, .label "memcpy")])
sym_block run_b30 := exec b30 (fS [(.r14, .label "memcpy")])
sym_block run_b31 := exec b31 (fS [(.r14, .label "memcpy")])
sym_block run_b32 := exec b32 (fS [(.rbx, .ptr 0 680), (.r14, .label "memcpy")])
sym_block run_b33 := exec b33 (fS [(.r14, .label "memcpy")])

end NativeRustcX64.SphincsVerifyProof.Parse
