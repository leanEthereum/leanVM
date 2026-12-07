module

public import NativeRustcArm.XmssVerify.Blocks
public meta import NativeRustcArm.Code.Xmss.XmssVerify.Part1

/-!
# The fold's blocks on AArch64, run by the symbolic executor

The loop head `b55` runs from `headS`: the level `z` the environment's variable `0` (below `32`),
X23 the level, X25 path node `z` (`pathS`, `base + 1084 + 16 z`), the constant registers known.
Each block after a call (`b56` to `b61`) runs from a fresh state of the frame (`postS`, X26 the key
and X29 the saved registers known); the exit `b62` runs in `b61`'s environment, from the state
`b61` ends in (`after`).
-/

namespace NativeRustcArm.XmssVerifyProof.Fold

open NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

/-- The state `exec ds S` ends in (`S` where it fails). -/
def after (ds : List Directive) (S : SState) : SState :=
  match exec ds S with
  | some (S', _) => S'
  | none => S

theorem exec_after {ds ds' : List Directive} {S S₁ : SState} {x : Exit}
    (h : exec ds S = some (S₁, x)) {res : Option (SState × Exit)}
    (h' : exec ds' (after ds S) = res) : exec ds' S₁ = res := by
  rw [after, h] at h'
  exact h'

/-- Path node `z`: `base + 1084 + 16 z`, `z` the variable `0`. -/
def pathS : Sym := .bin .add .W64 (.ptr 0 1084) (.un (.shift .LSL 4) .W64 (.var 0))

/-- The registers the loop head knows. -/
def headKnown : List (XReg × Sym) :=
  [(.X19, .ptr 0 3800), (.X20, .lit 1), (.X21, .ptr 0 4528), (.X22, .lit 3), (.X23, .var 0),
    (.X25, pathS), (.X26, .ptr 0 16), (.X29, .ptr 0 4688)]

/-- The loop head's state: `headKnown`, the level below `32`. -/
def headS : SState := init [(4784, true)] (.ptr 0 0) headKnown [] [(.var 0, 32)]

/-- The registers a block after a call knows: X26 the key, X29 the saved registers. -/
def postKnown : List (XReg × Sym) := [(.X26, .ptr 0 16), (.X29, .ptr 0 4688)]

/-- A fresh state of the frame with `postKnown`. -/
def postS : SState := init [(4784, true)] (.ptr 0 0) postKnown

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b55 := exec b55 headS
sym_block run_b56 := exec b56 postS
sym_block run_b57 := exec b57 postS
sym_block run_b58 := exec b58 postS
sym_block run_b59 := exec b59 postS
sym_block run_b60 := exec b60 postS
sym_block run_b61 := exec b61 postS
sym_block run_b62 := exec b62 (after b61 postS)

end NativeRustcArm.XmssVerifyProof.Fold
