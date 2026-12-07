module

public import NativeRustcX64.XmssVerify.Blocks
public meta import NativeRustcX64.Code.Xmss.XmssVerify
public meta import NativeRustcX64.XmssVerify.Frame

/-!
# The leaf's blocks on x86-64, run by the symbolic executor

Each block `b55` to `b61` runs from a fresh state of the frame (`Run.match_frame`) that knows RBP,
`P`'s address: `b55` from `leafS0`, `b56` from `leafS1` (R12 the leaf's address, R15 the ends'
copy, both set by `b55`), `b57` to `b61` from `leafS` (RBX the leaf's hasher too, set by `b56`).
-/

namespace NativeRustcX64.XmssVerifyProof.Leaf

open NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify

@[expose] public section

/-- At `b55`: RBP `P`'s address. -/
def leafS0 : SState := Run.frameState [(.rbp, .ptr 0 96)]

/-- At `b56`: RBP `P`'s address, R12 the leaf's address, R15 the ends' copy. -/
def leafS1 : SState := Run.frameState [(.rbp, .ptr 0 96), (.r12, .ptr 0 1776), (.r15, .ptr 0 280)]

/-- At `b57` to `b61`: RBX the leaf's hasher too. -/
def leafS : SState :=
  Run.frameState [(.rbx, .ptr 0 4368), (.rbp, .ptr 0 96), (.r12, .ptr 0 1776), (.r15, .ptr 0 280)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b55 := exec b55 leafS0
sym_block run_b56 := exec b56 leafS1
sym_block run_b57 := exec b57 leafS
sym_block run_b58 := exec b58 leafS
sym_block run_b59 := exec b59 leafS
sym_block run_b60 := exec b60 leafS
sym_block run_b61 := exec b61 leafS

end NativeRustcX64.XmssVerifyProof.Leaf
