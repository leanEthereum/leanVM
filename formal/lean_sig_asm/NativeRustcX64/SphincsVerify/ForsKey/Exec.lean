module

public import NativeRustcX64.SphincsVerify.ForsKey.State
public import Elf.X64.Sym
public meta import NativeRustcX64.Code.Sphincs.SphincsVerify
public meta import NativeRustcX64.SphincsVerify.ForsKey.State

/-!
# The FORS key's blocks, run by the symbolic executor (x86-64)

The blocks `b70` to `b74` run in the frame (`fS`: region 0 the frame, RSP its base, region 1 the
slots below it), from the registers each reads (`run_b<k>`).
-/

namespace NativeRustcX64.SphincsVerifyProof.ForsKey

open NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b70 := exec b70 (fS [])
sym_block run_b71 := exec b71 (fS [(.r14, .ptr 0 9168)])
sym_block run_b72 := exec b72 (fS [(.r14, .ptr 0 9168)])
sym_block run_b73 := exec b73 (fS [(.r14, .ptr 0 9168)])
sym_block run_b74 := exec b74 (fS [(.r14, .ptr 0 9168)])

end NativeRustcX64.SphincsVerifyProof.ForsKey
