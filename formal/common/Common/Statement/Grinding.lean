module

public import Mathlib.Data.Nat.Notation

/-!
# The security target and the grinding rule

Every verifier message's round-by-round error, after its grind, is at most `2^-securityBits`;
`grindingBits` is the grind that brings an error of `numerator / |E|` there. The polynomial
commitment scheme (`Pcs/Statement/Parameters.lean`) and every verifier built on the language read
them.
-/

@[expose] public section

namespace LeanVM.Protocol.Compile

/-- Every verifier message's round-by-round error, after its grind, is at most
`2^-securityBits`. -/
def securityBits : ℕ := 125

/-- The grind before a verifier message whose round-by-round error is `numerator / |E|`,
`|E| = 2^128`: the fewest bits that bring it to `2^-securityBits`. -/
def grindingBits (numerator : ℕ) : ℕ :=
  (if numerator ≤ 1 then 0 else Nat.log2 (numerator - 1) + 1) - (128 - securityBits)

end LeanVM.Protocol.Compile

end
