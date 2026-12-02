module

public import X86.Auto.ADSCalls
public import X86.Auto.Split
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Auto.ADSInvc279
public import X86.Auto.ADSInvc295

/-!
`Deferred_aggregate_deferred_claims_4926358f`: the step from cut `c279` (directive 279) to `c295`: 14 instructions
(directives 279 to 294), 1 calls, 0 inner back edges.
-/

namespace X86.Auto.ADS

open X86 X86.Sym X86.Auto.Split X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The step from `c279`.** Calls: `free`. -/
def Sc279 (k : Nat) (K Kc : Nat) : Prop :=
  Placed code k → Hfr → ∀ m, X86.Pilot.ADDefs.Pre K Kc m →
    StepOk stepX (RetQ (Post K) m) (cutc279 k K Kc m) [cutc295 k K Kc m]

end

end

end X86.Auto.ADS
