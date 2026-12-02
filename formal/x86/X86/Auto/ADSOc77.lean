module

public import X86.Auto.ADSCalls
public import X86.Auto.Split
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Auto.ADSInvc77
public import X86.Auto.ADSInvc158

/-!
`Deferred_aggregate_deferred_claims_4926358f`: the step from cut `c77`
(directive 77) to `c77`, `c158`: 74 instructions (directives 77 to 157), 5 calls, 3 inner back edges.
-/

namespace X86.Auto.ADS

open X86 X86.Sym X86.Auto.Split X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The step from `c77`.** Calls: `24F128E6absorbCs7AEUeLLfiuW_10stable_pcs`. -/
def Sc77 (k : Nat) (K Kc : Nat) : Prop :=
  Placed code k → Hab → ∀ m, X86.Pilot.ADDefs.Pre K Kc m →
    StepOk stepX (RetQ (Post K) m) (cutc77 k K Kc m) [cutc77 k K Kc m, cutc158 k K Kc m]

end

end

end X86.Auto.ADS
