module

public import NativeRustcX64.SphincsVerify.Parse.Env
public meta import Bridge.NativeRustcX64.Code.Sphincs.SphincsVerify
public meta import NativeRustcX64.SphincsVerify.Parse.State

/-!
# The parse's blocks run by the executor (`b0` to `b28`, x86-64)

`b0` the prologue, `b1` to `b4` one turn of the 17-opening loop, `b5` the scratch's `memset`, `b6` to
`b11` layer 0, `b12` to `b17` layer 1, `b18` to `b22` layer 2, `b23` to `b28` the assembly of the
parsed signature and the `H_msg` input. Blocks that read from `sigPtr` (R12) run in `fSig`, the
last (`b28`) in `fMsg`, pure frame blocks in `fS`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Parse

open NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 openS
sym_block run_b2 := exec b2 (fS [(.r14, .ptr 0 8344), (.rbp, .ptr 0 1568), (.rbx, .label "memcpy")])
sym_block run_b3 := exec b3 (fS [(.r14, .ptr 0 8344), (.rbx, .label "memcpy")])
sym_block run_b4 := exec b4 (init [])
sym_block run_b5 := exec b5 (fS [])
sym_block run_b6 := exec b6 (fSig [])
sym_block run_b7 := exec b7 (fSig [(.rbx, .ptr 0 8344), (.rbp, .label "memcpy")])
sym_block run_b8 := exec b8 (fS [(.r15, .ptr 0 16088), (.rbp, .label "memcpy")])
sym_block run_b9 := exec b9 (fS [(.r14, .ptr 0 9144), (.rbp, .label "memcpy")])
sym_block run_b10 := exec b10 (fS [(.rbx, .ptr 0 14488), (.rbp, .label "memcpy")])
sym_block run_b11 := exec b11 (fS [(.r14, .ptr 0 768), (.rbp, .label "memcpy")])
sym_block run_b12 := exec b12 (fSig [(.rbp, .label "memcpy")])
sym_block run_b13 := exec b13 (fSig [(.r15, .ptr 0 16088), (.rbx, .ptr 0 8344), (.rbp, .label "memcpy")])
sym_block run_b14 := exec b14 (fS [(.r15, .ptr 0 16088), (.rbp, .label "memcpy")])
sym_block run_b15 := exec b15 (fS [(.rbx, .ptr 0 9144), (.rbp, .label "memcpy")])
sym_block run_b16 := exec b16 (fS [(.r14, .ptr 0 768), (.r15, .ptr 0 14488), (.rbp, .label "memcpy")])
sym_block run_b17 := exec b17 (fS [(.r14, .ptr 0 768), (.rbp, .label "memcpy")])
sym_block run_b18 := exec b18 (fSig [(.rbp, .label "memcpy")])
sym_block run_b19 := exec b19 (fSig [(.rbp, .label "memcpy")])
sym_block run_b20 := exec b20 (fS [(.r15, .ptr 0 16088), (.rbp, .label "memcpy")])
sym_block run_b21 := exec b21 (fS [(.r14, .ptr 0 9144), (.rbp, .label "memcpy")])
sym_block run_b22 := exec b22 (fS [(.r15, .ptr 0 14488), (.rbp, .label "memcpy")])
sym_block run_b23 := exec b23 (fSig [(.rbp, .label "memcpy")])
sym_block run_b24 := exec b24 (fS [(.rbp, .label "memcpy")])
sym_block run_b25 := exec b25 (fS [(.rbp, .label "memcpy")])
sym_block run_b26 := exec b26 (fS [(.rbp, .label "memcpy")])
sym_block run_b27 := exec b27 (fS [(.rbp, .label "memcpy")])
sym_block run_b28 := exec b28 (fMsg [(.rbp, .label "memcpy")])

end NativeRustcX64.SphincsVerifyProof.Parse
