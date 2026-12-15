module

public import NativeRustcArm.XmssVerify.Blocks
public meta import NativeRustcArm.Code.Xmss.XmssVerify.Part2

/-!
# The leaf's blocks on AArch64, run by the symbolic executor

Each block `b39` to `b45` runs from a fresh state of the frame (`Run.match_frame`) with X24 the
leaf's address block `base + 6144`, X27 `base + 2856` and X29 the saved registers' address
`base + 6512` known; `b39` to `b41` also know X21, the key `base + 472` (`leafKnown21`).
-/

namespace NativeRustcArm.XmssVerifyProof.Leaf

open NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

/-- The registers the leaf knows throughout: X24, X27, X29. -/
def leafKnown : List (XReg × Sym) := [(.X24, .ptr 0 6144), (.X27, .ptr 0 2856), (.X29, .ptr 0 6512)]

/-- Before `b42` sets X21 to the leaf's address, it is the key. -/
def leafKnown21 : List (XReg × Sym) := (.X21, .ptr 0 472) :: leafKnown

/-- A fresh state of the frame with `leafKnown`. -/
def leafS : SState := init [(6608, true)] (.ptr 0 0) leafKnown

/-- A fresh state of the frame with `leafKnown21`. -/
def leafS21 : SState := init [(6608, true)] (.ptr 0 0) leafKnown21

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b39 := exec b39 leafS21
sym_block run_b40 := exec b40 leafS21
sym_block run_b41 := exec b41 leafS21
sym_block run_b42 := exec b42 leafS21
sym_block run_b43 := exec b43 leafS
sym_block run_b44 := exec b44 leafS
sym_block run_b45 := exec b45 leafS

end NativeRustcArm.XmssVerifyProof.Leaf
