module

public import NativeRustcX64.XmssVerify.Blocks
public import Elf.X64.Sym
public meta import NativeRustcX64.Code.Xmss.XmssVerify
public meta import NativeRustcX64.XmssVerify.Frame

/-!
# The digest's blocks, run by the symbolic executor (x86-64)

`b4` to `b10`, each ending in a call, run in the frame (`Run.frameState`: region 0 the frame, RSP
its base, region 1 the slots below it) from the registers each reads (`run_b<k>`).
-/

namespace NativeRustcX64.XmssVerifyProof.Digest

open NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b4 := exec b4 (Run.frameState [])
sym_block run_b5 := exec b5 (Run.frameState [(.r14, .ptr 0 1776), (.rbp, .ptr 0 96)])
sym_block run_b6 := exec b6 (Run.frameState [(.r14, .ptr 0 1776)])
sym_block run_b7 := exec b7 (Run.frameState [(.r14, .ptr 0 1776), (.r15, .label "memcpy")])
sym_block run_b8 := exec b8 (Run.frameState [(.r12, .ptr 0 280)])
sym_block run_b9 := exec b9 (Run.frameState [(.r12, .ptr 0 280), (.rbx, .ptr 0 4348)])
sym_block run_b10 := exec b10 (Run.frameState [(.r12, .ptr 0 280)])

end NativeRustcX64.XmssVerifyProof.Digest
