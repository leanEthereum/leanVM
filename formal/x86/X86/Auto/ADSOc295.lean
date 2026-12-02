module

public import X86.Auto.ADSCalls
public import X86.Auto.Split
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Auto.ADSInvc295
public import X86.Auto.ADSInvc304

/-!
`Deferred_aggregate_deferred_claims_4926358f`: the step from cut `c295`
(directive 295) to `c295`, `c304`: 8 instructions (directives 295 to 303), 1 calls, 0 inner back edges.
-/

namespace X86.Auto.ADS

open X86 X86.Sym X86.Auto.Split X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The step from `c295`.** Calls: `8qCRhfCNfKk_11aggregation8deferred5round`. -/
def Sc295 (k : Nat) (K Kc : Nat) : Prop :=
  Placed code k → Hrd Kc → ∀ m, X86.Pilot.ADDefs.Pre K Kc m →
    StepOk stepX (RetQ (Post K) m) (cutc295 k K Kc m) [cutc295 k K Kc m, cutc304 k K Kc m]

end

end

end X86.Auto.ADS
