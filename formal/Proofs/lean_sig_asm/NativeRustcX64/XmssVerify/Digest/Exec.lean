module

public import NativeRustcX64.XmssVerify.Digest.State
public import Elf.X64.Sym
public meta import Bridge.NativeRustcX64.Code.Xmss.XmssVerify
public meta import NativeRustcX64.XmssVerify.Digest.State

/-!
# The digest's blocks, run by the symbolic executor (x86-64)

`b4` with the input buffers (`inS`), `b5` in the frame (`Run.frameState`), RBX the input's copy
at `1952`.
-/

namespace NativeRustcX64.XmssVerifyProof.Digest

open NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b4 := exec b4 inS
sym_block run_b5 := exec b5 (Run.frameState [(.rbx, .ptr 0 1952)])

end NativeRustcX64.XmssVerifyProof.Digest
