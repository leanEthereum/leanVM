module

public import X86.Auto.ADSCalls
public import X86.Auto.Split
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Auto.ADSInvc468

/-!
`Deferred_aggregate_deferred_claims_4926358f`: the step from cut `c468` (directive 468) to the return: 71 instructions
(directives 468 to 545), 8 calls, 0 inner back edges.
-/

namespace X86.Auto.ADS

open X86 X86.Sym X86.Auto.Split X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The step from `c468`.** Calls: `NfKk_11aggregation5hintsNtB2_5Hints4push`, `free`, `malloc`. -/
def Sc468 (k : Nat) (K Kc : Nat) : Prop :=
  Placed code k → Hhp Kc → Hmal → Hfr → ∀ m, X86.Pilot.ADDefs.Pre K Kc m →
    StepOk stepX (RetQ (Post K) m) (cutc468 k K Kc m) []

end

end

end X86.Auto.ADS
