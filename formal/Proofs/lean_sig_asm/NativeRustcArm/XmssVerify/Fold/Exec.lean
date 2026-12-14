module

public import NativeRustcArm.XmssVerify.Blocks
public meta import Bridge.NativeRustcArm.Code.Xmss.XmssVerify.Part1
public meta import Bridge.NativeRustcArm.Code.Xmss.XmssVerify.Part2

/-!
# The fold's blocks on AArch64, run by the symbolic executor

The loop head `b46` runs from `headS`: the level `z` the environment's variable `0` (below `32`),
`18 z` its variable `1` (below `559`), X24 path node `z` (`pathS`, `base + 72 + 18 z`), the
constant registers known, the current node in `nodeRegs` unknown. Each block after a call (`b47`
to `b51`) runs from a fresh state of the frame with X23, X26 the key and X29 the saved registers
known (`postS`); the root's comparison (`b52` to `b69`, checked in `Fold.Exit`, and `b70`) from one
with X29 known (`cmpS`).
-/

namespace NativeRustcArm.XmssVerifyProof.Fold

open NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

/-- Path node `z`: `base + 72 + 18 z`, `18 z` the variable `1`. -/
def pathS : Sym := .bin .add .W64 (.ptr 0 72) (.var 1)

/-- The registers the loop head knows. -/
def headKnown : List (XReg × Sym) :=
  [(.X19, .ptr 0 1968), (.X20, .lit 1), (.X21, .ptr 0 4744), (.X22, .var 0), (.X23, .ptr 0 4720),
    (.X24, pathS), (.X25, .lit 2), (.X26, .ptr 0 32), (.X28, .ptr 0 3264), (.X29, .ptr 0 5088)]

/-- The loop head's state: `headKnown`, the level below `32`, `18 z` below `559`. -/
def headS : SState :=
  init [(5184, true)] (.ptr 0 0) headKnown [] [(.var 0, 32), (.var 1, 559)]

/-- The registers a block after a call knows: X23 `base + 4720`, X26 the key, X29 the saved
registers. -/
def postKnown : List (XReg × Sym) := [(.X23, .ptr 0 4720), (.X26, .ptr 0 32), (.X29, .ptr 0 5088)]

/-- A fresh state of the frame with `postKnown`. -/
def postS : SState := init [(5184, true)] (.ptr 0 0) postKnown

/-- A fresh state of the frame, X29 the saved registers known. -/
def cmpS : SState := init [(5184, true)] (.ptr 0 0) [(.X29, .ptr 0 5088)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b46 := exec b46 headS
sym_block run_b47 := exec b47 postS
sym_block run_b48 := exec b48 postS
sym_block run_b49 := exec b49 postS
sym_block run_b50 := exec b50 postS
sym_block run_b51 := exec b51 postS
sym_block run_b70 := exec b70 cmpS

end NativeRustcArm.XmssVerifyProof.Fold
