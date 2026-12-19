module

public import NativeRustcArm.XmssVerify.Blocks
public meta import Bridge.NativeRustcArm.Code.Xmss.XmssVerify.Part2

/-!
# The leaf's blocks on AArch64, run by the symbolic executor

Each block `b39` to `b45` runs from a fresh state of the frame (`Run.match_frame`) with X23 the
leaf's address block `base + 6144`, X26 `base + 2856` and X29 the saved registers' address
`base + 6512` known; `b42` to `b45` also know X28, the key `base + 472` (`leafKnown28`).
-/

namespace NativeRustcArm.XmssVerifyProof.Leaf

open NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

/-- The registers the leaf knows throughout: X23, X26, X29. -/
def leafKnown : List (XReg × Sym) := [(.X23, .ptr 0 6144), (.X26, .ptr 0 2856), (.X29, .ptr 0 6512)]

/-- After `b41` sets X28 to the key `base + 472`. -/
def leafKnown28 : List (XReg × Sym) := (.X28, .ptr 0 472) :: leafKnown

/-- A fresh state of the frame with `leafKnown`. -/
def leafS : SState := init [(6608, true)] (.ptr 0 0) leafKnown

/-- A fresh state of the frame with `leafKnown28`. -/
def leafS28 : SState := init [(6608, true)] (.ptr 0 0) leafKnown28

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b39 := exec b39 leafS
sym_block run_b40 := exec b40 leafS
sym_block run_b41 := exec b41 leafS
sym_block run_b42 := exec b42 leafS28
sym_block run_b43 := exec b43 leafS28
sym_block run_b44 := exec b44 leafS28
sym_block run_b45 := exec b45 leafS28

end NativeRustcArm.XmssVerifyProof.Leaf
