module

public import NativeRustcX64.SphincsVerify.Frame
public import Elf.X64.Sym
public import Bridge.NativeRustcX64.Code.Sphincs.SphincsVerify
public meta import Bridge.NativeRustcX64.Code.Sphincs.SphincsVerify
public meta import NativeRustcX64.SphincsVerify.Frame

/-!
# The digest's other blocks, run by the symbolic executor (x86-64)

`b29` (the call of `keccak256::hash`), `b30` (alignment), `b32` (the index's words and the call of
`memcpy` that copies the leaves) and `b33` (the FORS loop's registers), each from the frame's state
(`Run.frameState`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b29 := exec b29 (Run.frameState [(.r14, .ptr 0 8344)])
sym_block run_b30 := exec b30 (Run.frameState [])
sym_block run_b32 := exec b32 (Run.frameState [])
sym_block run_b33 := exec b33 (Run.frameState [])

end NativeRustcX64.SphincsVerifyProof.Digest
