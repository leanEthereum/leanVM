module

public import NativeRustcX64.XmssVerify.Blocks
public meta import NativeRustcX64.Code.Xmss.XmssVerify
public meta import NativeRustcX64.XmssVerify.Frame

/-!
# The leaf's blocks on x86-64, run by the symbolic executor

Each block `b48` to `b53` runs from a fresh state of the frame (`Run.match_frame`) that knows R15,
`P`'s address: `b48` from `leafS0`, `b49` from `leafS1` (RBX the ends' copy, set by `b48`),
`b50` to `b53` from `leafS` (R14 the leaf's hasher too, set by `b49`).
-/

namespace NativeRustcX64.XmssVerifyProof.Leaf

open NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify

@[expose] public section

/-- At `b48`: R15 `P`'s address. -/
def leafS0 : SState := Run.frameState [(.r15, .ptr 0 90)]

/-- At `b49`: R15 `P`'s address, RBX the ends' copy. -/
def leafS1 : SState := Run.frameState [(.rbx, .ptr 0 704), (.r15, .ptr 0 90)]

/-- At `b50` to `b53`: R14 the leaf's hasher too. -/
def leafS : SState := Run.frameState [(.rbx, .ptr 0 704), (.r14, .ptr 0 5296), (.r15, .ptr 0 90)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b48 := exec b48 leafS0
sym_block run_b49 := exec b49 leafS1
sym_block run_b50 := exec b50 leafS
sym_block run_b51 := exec b51 leafS
sym_block run_b52 := exec b52 leafS
sym_block run_b53 := exec b53 leafS

end NativeRustcX64.XmssVerifyProof.Leaf
