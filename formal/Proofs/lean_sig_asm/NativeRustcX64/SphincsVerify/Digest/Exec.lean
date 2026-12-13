module

public import NativeRustcX64.SphincsVerify.Frame
public import Elf.X64.Sym
public import Elf.X64.RepMovs
public import Bridge.NativeRustcX64.Code.Sphincs.SphincsVerify
public meta import Bridge.NativeRustcX64.Code.Sphincs.SphincsVerify
public meta import NativeRustcX64.SphincsVerify.Frame
public import NativeRustcX64.SphincsVerify.Digest.MovState
public meta import NativeRustcX64.SphincsVerify.Digest.MovState

/-!
# The digest's other blocks, run by the symbolic executor (x86-64)

`b28` (the call of `keccak256::hash`), `b29` (alignment), and `b31` in three parts (`b31_split`): the
directives before the `rep movsq` from the frame's state (`Run.frameState`), the `rep movsq`
(`s31m`), the rest from there.
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

@[expose] public section

/-- `b31` is its directives before the `rep movsq`, the `rep movsq`, and the rest. -/
theorem b31_split : b31 = b31.take 19 ++ (repMovsq :: b31.drop 20) := by decide +kernel

end

sym_block run_b28 := exec b28 (Run.frameState [(.rbx, .ptr 0 120)])
sym_block run_b29 := exec b29 (Run.frameState [])
sym_block run_b31Pre := exec (b31.take 19) (Run.frameState [])
sym_block run_b31Post := exec (b31.drop 20) s31m

end NativeRustcX64.SphincsVerifyProof.Digest
