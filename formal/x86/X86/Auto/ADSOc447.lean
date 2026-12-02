module

public import X86.Auto.ADSCalls
public import X86.Auto.Split
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Auto.ADSInvc447
public import X86.Auto.ADSInvc468
public import X86.Auto.ADSInvc458

/-!
`Deferred_aggregate_deferred_claims_4926358f`: the step from cut `c447`
(directive 447) to `c468`, `c458`: 10 instructions (directives 447 to 457), 0 calls, 0 inner back edges.
-/

namespace X86.Auto.ADS

open X86 X86.Sym X86.Auto.Split X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The step from `c447`.** Calls: none. -/
def Sc447 (k : Nat) (K Kc : Nat) : Prop :=
  Placed code k → ∀ m, X86.Pilot.ADDefs.Pre K Kc m →
    StepOk stepX (RetQ (Post K) m) (cutc447 k K Kc m) [cutc468 k K Kc m, cutc458 k K Kc m]

end

end

end X86.Auto.ADS
