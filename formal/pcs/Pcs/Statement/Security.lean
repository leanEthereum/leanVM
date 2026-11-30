module

public import Pcs.Statement.Parameters
public import Mathlib.Basic.ENNReal.Operations

/-!
# The round-by-round error

The error every verifier message of leanVM's protocol is held to after its grind, the security
target `securityBits` as a probability: the bound the round-by-round specifications
(`Common.Statement.Verifier.RoundByRound`) of the scheme and of leanVM's verifier are stated with.
-/

@[expose] public section

namespace LeanVM.Protocol.Compile

/-- The round-by-round error every verifier message is held to after its grind,
`2^-securityBits = 2^-125`. -/
noncomputable def εmsg : ENNReal := 2⁻¹ ^ securityBits

end LeanVM.Protocol.Compile

end
