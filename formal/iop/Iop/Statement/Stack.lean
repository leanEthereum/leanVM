module

public import Common.Statement.Field

/-!
# The stack's claims

What every claim on the committed stack is: a weight on the stack and the value it claims.
-/

@[expose] public section

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters

/-- A claim on the stack: the weight it puts on the stack, and the value it claims for it. -/
abbrev StackClaim : Type := (List E → E) × E

end LeanVM.Protocol.Verifier

end
