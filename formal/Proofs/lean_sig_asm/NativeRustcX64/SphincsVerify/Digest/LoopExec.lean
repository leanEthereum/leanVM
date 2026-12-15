module

public import NativeRustcX64.SphincsVerify.Digest.LoopState
public import Elf.X64.Sym
public import Bridge.NativeRustcX64.Code.Sphincs.SphincsVerify
public meta import NativeRustcX64.SphincsVerify.Digest.LoopState
public meta import Bridge.NativeRustcX64.Code.Sphincs.SphincsVerify

/-!
# The digest's bit loop `b31`, run by the symbolic executor (x86-64)

`run_b31`: one turn from `s31`; `leafSym`, the leaf's value it stores at `RBX`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b31 := exec b31 s31

@[expose] public section

/-- The leaf's value a turn stores (the newest write of `run_b31`'s state). -/
def leafSym : Sym := match exec b31 s31 with
  | some (S, _) => (S.mem.headD ⟨0, 0, 0, .lit 0⟩).v
  | none => .lit 0

end

end NativeRustcX64.SphincsVerifyProof.Digest
