module

public import X86.Auto.ADSCalls
public import X86.Auto.Split
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Auto.ADSInvc458
public import X86.Auto.ADSInvc468

/-!
`Deferred_aggregate_deferred_claims_4926358f`: the step from cut `c458`
(directive 458) to `c458`, `c468`: 9 instructions (directives 458 to 467), 1 calls, 0 inner back edges.
-/

namespace X86.Auto.ADS

open X86 X86.Sym X86.Auto.Split X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The step from `c458`.** Calls: `8qCRhfCNfKk_11aggregation8deferred5round`. -/
def Sc458 (k : Nat) (K Kc : Nat) : Prop :=
  Placed code k → Hrd Kc → ∀ m, X86.Pilot.ADDefs.Pre K Kc m →
    StepOk stepX (RetQ (Post K) m) (cutc458 k K Kc m) [cutc458 k K Kc m, cutc468 k K Kc m]

end

end

end X86.Auto.ADS
