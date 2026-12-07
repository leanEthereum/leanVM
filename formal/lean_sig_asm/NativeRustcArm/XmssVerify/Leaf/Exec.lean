module

public import NativeRustcArm.XmssVerify.Blocks
public meta import NativeRustcArm.Code.Xmss.XmssVerify.Part1

/-!
# The leaf's blocks on AArch64, run by the symbolic executor

Each block `b48` to `b54` runs from a fresh state of the frame (`Run.match_frame`) with X26 the
key `base + 16` and X29 the saved registers' address `base + 4688` known.
-/

namespace NativeRustcArm.XmssVerifyProof.Leaf

open NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

/-- The registers the leaf knows: X26 the key, X29 the saved registers. -/
def leafKnown : List (XReg × Sym) := [(.X26, .ptr 0 16), (.X29, .ptr 0 4688)]

/-- A fresh state of the frame with `leafKnown`. -/
def leafS : SState := init [(4784, true)] (.ptr 0 0) leafKnown

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b48 := exec b48 leafS
sym_block run_b49 := exec b49 leafS
sym_block run_b50 := exec b50 leafS
sym_block run_b51 := exec b51 leafS
sym_block run_b52 := exec b52 leafS
sym_block run_b53 := exec b53 leafS
sym_block run_b54 := exec b54 leafS

end NativeRustcArm.XmssVerifyProof.Leaf
