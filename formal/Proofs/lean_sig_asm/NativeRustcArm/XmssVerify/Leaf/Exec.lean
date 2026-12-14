module

public import NativeRustcArm.XmssVerify.Blocks
public meta import Bridge.NativeRustcArm.Code.Xmss.XmssVerify.Part1

/-!
# The leaf's blocks on AArch64, run by the symbolic executor

Each block `b39` to `b45` runs from a fresh state of the frame (`Run.match_frame`) with X23 a chain
step's address `base + 4720`, X28 the digits `base + 3264` and X29 the saved registers' address
`base + 5088` known.
-/

namespace NativeRustcArm.XmssVerifyProof.Leaf

open NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

/-- The registers the leaf knows: X23, X28, X29. -/
def leafKnown : List (XReg × Sym) := [(.X23, .ptr 0 4720), (.X28, .ptr 0 3264), (.X29, .ptr 0 5088)]

/-- A fresh state of the frame with `leafKnown`. -/
def leafS : SState := init [(5184, true)] (.ptr 0 0) leafKnown

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b39 := exec b39 leafS
sym_block run_b40 := exec b40 leafS
sym_block run_b41 := exec b41 leafS
sym_block run_b42 := exec b42 leafS
sym_block run_b43 := exec b43 leafS
sym_block run_b44 := exec b44 leafS
sym_block run_b45 := exec b45 leafS

end NativeRustcArm.XmssVerifyProof.Leaf
