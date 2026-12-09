module

public import NativeRustcX64.XmssVerify.Blocks
public meta import NativeRustcX64.Code.Xmss.XmssVerify
public meta import NativeRustcX64.XmssVerify.Frame

/-!
# The leaf's blocks on x86-64, run by the symbolic executor

Each block `b46` to `b51` runs from a fresh state of the frame (`Run.match_frame`) that knows RBP,
`P`'s address: `b46` from `leafS0`, `b47` from `leafS1` (R14 the ends' copy, set by `b46`),
`b48` to `b51` from `leafS` (RBX the leaf's hasher too, set by `b47`).
-/

namespace NativeRustcX64.XmssVerifyProof.Leaf

open NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify

@[expose] public section

/-- At `b46`: RBP `P`'s address. -/
def leafS0 : SState := Run.frameState [(.rbp, .ptr 0 74)]

/-- At `b47`: RBP `P`'s address, R14 the ends' copy. -/
def leafS1 : SState := Run.frameState [(.r14, .ptr 0 352), (.rbp, .ptr 0 74)]

/-- At `b48` to `b51`: RBX the leaf's hasher too. -/
def leafS : SState := Run.frameState [(.rbx, .ptr 0 1952), (.r14, .ptr 0 352), (.rbp, .ptr 0 74)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b46 := exec b46 leafS0
sym_block run_b47 := exec b47 leafS1
sym_block run_b48 := exec b48 leafS
sym_block run_b49 := exec b49 leafS
sym_block run_b50 := exec b50 leafS
sym_block run_b51 := exec b51 leafS

end NativeRustcX64.XmssVerifyProof.Leaf
