module

public import NativeRustcX64.SphincsVerify.Digest.Call
public import NativeRustcX64.SphincsVerify.Digest.State
public import Elf.X64.Sym
public meta import NativeRustcX64.Code.Sphincs.SphincsVerify
public meta import NativeRustcX64.SphincsVerify.Digest.State

/-!
# The digest's blocks, run by the symbolic executor (x86-64)

The blocks `b35` to `b40`, `b42` and `b43` run in the frame (`Run.frameState`: region 0 the frame,
RSP its base, region 1 the slots below it), from the registers each reads (`run_b<k>`); `b34`
also reads the raw signature and the message (`s34`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b34 := exec b34 s34
sym_block run_b35 := exec b35 (Run.frameState [(.r14, .ptr 0 10112)])
sym_block run_b36 := exec b36 (Run.frameState [(.rbx, .ptr 0 3272), (.r14, .ptr 0 10112)])
sym_block run_b37 := exec b37 (Run.frameState [(.rbx, .ptr 0 3272)])
sym_block run_b38 := exec b38 (Run.frameState [(.rbx, .ptr 0 3272)])
sym_block run_b39 := exec b39 (Run.frameState [(.rbx, .ptr 0 3272)])
sym_block run_b40 := exec b40 (Run.frameState [])
sym_block run_b42 := exec b42 (Run.frameState [])
sym_block run_b43 := exec b43 (Run.frameState [])

end NativeRustcX64.SphincsVerifyProof.Digest
