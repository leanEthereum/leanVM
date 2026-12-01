/-
  Zkvm.EndToEnd.Claims

  What the verifier program's claims say about a stack: the semantics of a stack claim (a weight
  function and a value) and of a column claim placed on the stack by the layout. The interface
  between the front phases' bridges and the opening's.
-/

module

public import Zkvm.Verifier.Claims
import Zkvm.Verifier
public import Snark.Piop.Field
public import Pcs.Statement.Scheme

/-!
# The claims of the verifier program

The verifier program (`Zkvm.Verifier`) accumulates claims about the committed
stack as data: column claims (`Verifier.ColumnClaim`: a global column, a point, a value), placed on
the stack by the layout (`ColumnClaim.onStack`), and the ring-switching claim, each a
`StackClaim`: a weight function on points of the stack's cube and a value. The opening batches
them and WHIR checks the batch against the committed word.

`StackClaim.Holds μ c q` is the claim's meaning for a stack `q` on `μ` variables: the inner product
of the weight's values on the cube with the stack is the value. `boolPoint μ x` is the cube point
of index `x`, bit `0` first, as the verifier writes points (`eq_eval`, `selector_point`,
`crates/verifier/src/multilinear.rs`). A weight function means what WHIR checks of
it only if it is the multilinear extension of its values on the cube (`IsMultilinearFn`): WHIR's
terminal check evaluates it at a random point.

The front phases' bridges end on "no candidate of the commitment satisfies the claims", in these
terms; the opening's bridge starts from it.
-/

namespace LeanVM.Protocol.EndToEnd

open LeanVM.Parameters LeanVM.Protocol.Verifier Iop Iop.EndToEnd

@[expose] public section

-- `boolPoint`, `StackClaim.Holds` and `IsMultilinearFn` are the statement's
-- (`Pcs/Statement/Scheme.lean`).

/-- Every column claim of a list holds of the stack, each placed on the stack by the layout. -/
def ColumnClaimsHold (layout : Layout) (cs : List ColumnClaim) (q : Column layout.stackLog) :
    Prop :=
  ∀ c ∈ cs, StackClaim.Holds layout.stackLog (c.stackClaim layout) q

/-- Every claim of the list holds of the stack `q`, by a reading `H` of a claim (for leanISA,
`Front.WireHolds`: the `KECCAK` output lanes read as the derived columns they claim, every other
column on the stack). -/
def ClaimsHoldBy {layout : Layout} (H : ColumnClaim → Column layout.stackLog → Prop)
    (cs : List ColumnClaim) (q : Column layout.stackLog) : Prop :=
  ∀ c ∈ cs, H c q

end
end LeanVM.Protocol.EndToEnd
