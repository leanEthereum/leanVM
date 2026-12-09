module

public import NativeRustcArm.XmssVerify.Blocks
public meta import NativeRustcArm.Code.Xmss.XmssVerify.Part1
public meta import NativeRustcArm.Code.Xmss.XmssVerify.Part2

/-!
# The fold's blocks on AArch64, run by the symbolic executor

The loop head `b48` runs from `headS`: the level `z` the environment's variable `0` (below `32`),
`18 z` its variable `1` (below `559`), X22 path node `z` (`pathS`, `base + 64 + 18 z`), the
constant registers known, the current node in `nodeRegs` unknown. Each block after a call (`b49`
to `b54`) runs from a fresh state of the frame with X26 the key and X29 the saved registers known
(`postS`); the root's comparison (`b55` to `b72`, checked in `Fold.Exit`, and `b73`) from one with
X29 known (`cmpS`).
-/

namespace NativeRustcArm.XmssVerifyProof.Fold

open NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

/-- Path node `z`: `base + 64 + 18 z`, `18 z` the variable `1`. -/
def pathS : Sym := .bin .add .W64 (.ptr 0 64) (.var 1)

/-- The registers the loop head knows. -/
def headKnown : List (XReg × Sym) :=
  [(.X19, .lit 1), (.X20, .var 0), (.X21, .ptr 0 5424), (.X22, pathS), (.X23, .ptr 0 5056),
    (.X24, .ptr 0 5080), (.X25, .lit 2), (.X26, .ptr 0 24), (.X28, .ptr 0 3256),
    (.X29, .ptr 0 5568)]

/-- The loop head's state: `headKnown`, the level below `32`, `18 z` below `559`. -/
def headS : SState :=
  init [(5664, true)] (.ptr 0 0) headKnown [] [(.var 0, 32), (.var 1, 559)]

/-- The registers a block after a call knows: X26 the key, X29 the saved registers. -/
def postKnown : List (XReg × Sym) := [(.X26, .ptr 0 24), (.X29, .ptr 0 5568)]

/-- A fresh state of the frame with `postKnown`. -/
def postS : SState := init [(5664, true)] (.ptr 0 0) postKnown

/-- A fresh state of the frame, X29 the saved registers known. -/
def cmpS : SState := init [(5664, true)] (.ptr 0 0) [(.X29, .ptr 0 5568)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b48 := exec b48 headS
sym_block run_b49 := exec b49 postS
sym_block run_b50 := exec b50 postS
sym_block run_b51 := exec b51 postS
sym_block run_b52 := exec b52 postS
sym_block run_b53 := exec b53 postS
sym_block run_b54 := exec b54 postS
sym_block run_b73 := exec b73 cmpS

end NativeRustcArm.XmssVerifyProof.Fold
