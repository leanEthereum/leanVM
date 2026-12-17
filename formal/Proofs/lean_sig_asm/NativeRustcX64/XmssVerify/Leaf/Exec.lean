module

public import NativeRustcX64.XmssVerify.Blocks
public meta import Bridge.NativeRustcX64.Code.Xmss.XmssVerify
public meta import NativeRustcX64.XmssVerify.Frame

/-!
# The leaf's blocks on x86-64, run by the symbolic executor

Each block `b45` to `b50` runs from a fresh state of the frame (`Run.match_frame`) that knows R15,
`P`'s address: `b45` from `leafS0`, `b46` from `leafS1` (RBX the ends' copy, set by `b45`),
`b47` to `b50` from `leafS` (R14 the leaf's hasher too, set by `b46`).
-/

namespace NativeRustcX64.XmssVerifyProof.Leaf

open NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify

@[expose] public section

/-- At `b45`: R15 `P`'s address. -/
def leafS0 : SState := Run.frameState [(.r15, .ptr 0 172)]

/-- At `b46`: R15 `P`'s address, RBX the ends' copy. -/
def leafS1 : SState := Run.frameState [(.rbx, .ptr 0 1136), (.r15, .ptr 0 172)]

/-- At `b47` to `b50`: R14 the leaf's hasher too. -/
def leafS : SState := Run.frameState [(.r14, .ptr 0 2736), (.rbx, .ptr 0 1136), (.r15, .ptr 0 172)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b45 := exec b45 leafS0
sym_block run_b46 := exec b46 leafS1
sym_block run_b47 := exec b47 leafS
sym_block run_b48 := exec b48 leafS
sym_block run_b49 := exec b49 leafS
sym_block run_b50 := exec b50 leafS

end NativeRustcX64.XmssVerifyProof.Leaf
