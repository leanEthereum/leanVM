module

public import Spec.Common.Field

/-!
# A claim on a committed stack

The prover of a polynomial IOP commits one stack, a column of `2^μ` values in `K`. A claim on it (`StackClaim`) is a weight function `w` and a value `t`: the verifier's openings and reductions return such claims. When a claim holds of a stack is `Theory/Iop/Stack.lean`'s (`StackClaim.Holds`).
-/

@[expose] public section

namespace Iop

open Common.Parameters

/-- A claim on the stack: the weight it puts on the stack, and the value it claims for it. -/
abbrev StackClaim : Type := (List E → E) × E

end Iop

end
