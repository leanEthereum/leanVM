module

public import NativeRustcArm.XmssVerify.Blocks
public meta import NativeRustcArm.Code.Xmss.XmssVerify.Part1

/-!
# The leaf's blocks on AArch64, run by the symbolic executor

Each block `b41` to `b47` runs from a fresh state of the frame (`Run.match_frame`) with X23 a chain
step's address `base + 5056`, X28 the digits `base + 3256` and X29 the saved registers' address
`base + 5568` known.
-/

namespace NativeRustcArm.XmssVerifyProof.Leaf

open NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

/-- The registers the leaf knows: X23, X28, X29. -/
def leafKnown : List (XReg × Sym) := [(.X23, .ptr 0 5056), (.X28, .ptr 0 3256), (.X29, .ptr 0 5568)]

/-- A fresh state of the frame with `leafKnown`. -/
def leafS : SState := init [(5664, true)] (.ptr 0 0) leafKnown

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b41 := exec b41 leafS
sym_block run_b42 := exec b42 leafS
sym_block run_b43 := exec b43 leafS
sym_block run_b44 := exec b44 leafS
sym_block run_b45 := exec b45 leafS
sym_block run_b46 := exec b46 leafS
sym_block run_b47 := exec b47 leafS

end NativeRustcArm.XmssVerifyProof.Leaf
