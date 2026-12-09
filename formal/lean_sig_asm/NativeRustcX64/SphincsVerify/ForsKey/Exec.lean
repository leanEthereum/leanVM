module

public import NativeRustcX64.SphincsVerify.ForsKey.State
public import Elf.X64.Sym
public meta import NativeRustcX64.Code.Sphincs.SphincsVerify
public meta import NativeRustcX64.SphincsVerify.ForsKey.State

/-!
# The FORS key's blocks, run by the symbolic executor (x86-64)

The blocks `b81` to `b85` run in the frame (`fS`: region 0 the frame, RSP its base, region 1 the
slots below it), from the registers each reads (`run_b<k>`).
-/

namespace NativeRustcX64.SphincsVerifyProof.ForsKey

open NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b81 := exec b81 (fS [])
sym_block run_b82 := exec b82 (fS [(.r14, .ptr 0 3272)])
sym_block run_b83 := exec b83 (fS [(.r14, .ptr 0 3272)])
sym_block run_b84 := exec b84 (fS [(.r14, .ptr 0 3272)])
sym_block run_b85 := exec b85 (fS [(.r14, .ptr 0 3272)])

end NativeRustcX64.SphincsVerifyProof.ForsKey
