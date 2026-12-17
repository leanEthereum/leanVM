module

public import NativeRustcArm.XmssVerify.Blocks
public meta import Bridge.NativeRustcArm.Code.Xmss.XmssVerify.Part1
public meta import Bridge.NativeRustcArm.Code.Xmss.XmssVerify.Part2
public meta import Bridge.NativeRustcArm.Code.Xmss.XmssVerify.Part3

/-!
# The fold's blocks on AArch64, run by the symbolic executor

The loop head `b46` runs from `headS`: the level `z` the environment's variable `0` (below `32`),
`20 z` its variable `1` (below `621`), X24 path node `z` (`pathS`, `base + 512 + 20 z`), the
constant registers known, the leaf index in X20 and the current node in `nodeRegs` unknown. Each
block after a call (`b47` to `b51`) runs from a fresh state of the frame with X28, X23 and X29
known (`postS`); the root's comparison (`b52` to `b71`, checked in `Fold.Exit`, and `b72`) from one
with X29 known (`cmpS`).
-/

namespace NativeRustcArm.XmssVerifyProof.Fold

open NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

/-- Path node `z`: `base + 512 + 20 z`, `20 z` the variable `1`. -/
def pathS : Sym := .bin .add .W64 (.ptr 0 512) (.var 1)

/-- The registers the loop head knows. -/
def headKnown : List (XReg × Sym) :=
  [(.X19, .ptr 0 2856), (.X28, .ptr 0 472), (.X21, .ptr 0 6168), (.X22, .var 0),
    (.X23, .ptr 0 6144), (.X24, pathS), (.X25, .lit 2), (.X26, .ptr 0 2776), (.X29, .ptr 0 6512)]

/-- The loop head's state: `headKnown`, the level below `32`, `20 z` below `621`. -/
def headS : SState :=
  init [(6608, true)] (.ptr 0 0) headKnown [] [(.var 0, 32), (.var 1, 621)]

/-- The registers a block after a call knows: X28 the key `base + 472`, X23 `base + 6144`, X29 the
saved registers. -/
def postKnown : List (XReg × Sym) := [(.X28, .ptr 0 472), (.X23, .ptr 0 6144), (.X29, .ptr 0 6512)]

/-- A fresh state of the frame with `postKnown`. -/
def postS : SState := init [(6608, true)] (.ptr 0 0) postKnown

/-- A fresh state of the frame, X29 the saved registers known. -/
def cmpS : SState := init [(6608, true)] (.ptr 0 0) [(.X29, .ptr 0 6512)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b46 := exec b46 headS
sym_block run_b47 := exec b47 postS
sym_block run_b48 := exec b48 postS
sym_block run_b49 := exec b49 postS
sym_block run_b50 := exec b50 postS
sym_block run_b51 := exec b51 postS
sym_block run_b72 := exec b72 cmpS

end NativeRustcArm.XmssVerifyProof.Fold
