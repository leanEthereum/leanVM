module

public import NativeVm.Model.Tables

/-!
# Phase 5: the public input

Models `publicInputPhase` (`Statement/Verifier/Lib.lean`, `lib.rs`).

**Takes** the layout and the public input's four words `w`. **Samples** one challenge `c`;
reads nothing. **Returns** the three memory columns' claims at `(c, 0, …, 0)` (the memory's
log-size coordinates): the first two limbs interpolate `w[l]` and `w[2 + l]` at `c`, and the third
is zero (`digestHalves`: the halves are `E(w0, w1, 0)`, `E(w2, w3, 0)`).
-/

@[expose] public section

namespace NativeVm.Model

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- **Phase 5** (`publicInputPhase`). -/
def publicInputPhase (layout : LayoutW) (publicInput : Vector UInt64 4) :
    VM (Array ColumnClaimW) := do
  let publicChallenge ← sampleChallenge
  let limbValue (limb : Nat) :=
    multilinearEval #[EW.ofK publicInput[limb]!, EW.ofK publicInput[2 + limb]!] #[publicChallenge]
  let publicPoint := #[publicChallenge] ++
    Array.replicate ((layout.placement memory0).variableCount - 1) 0
  pure #[⟨memory0, publicPoint, limbValue 0⟩, ⟨memory1, publicPoint, limbValue 1⟩,
    ⟨memory2, publicPoint, 0⟩]

end NativeVm.Model
