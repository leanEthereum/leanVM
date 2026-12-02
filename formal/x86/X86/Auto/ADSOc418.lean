module

public import X86.Auto.ADSCalls
public import X86.Auto.Split
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Auto.ADSInvc418
public import X86.Auto.ADSInvc447

/-!
`Deferred_aggregate_deferred_claims_4926358f`: the step from cut `c418`
(directive 418) to `c418`, `c447`: 28 instructions (directives 418 to 545), 3 calls, 0 inner back edges.
-/

namespace X86.Auto.ADS

open X86 X86.Sym X86.Auto.Split X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The step from `c418`.** Calls: `primitives11multilinear15eq_table_serial`,
    `RHrTo4UN0_17stable_primitives5field4axpy`, `free`. -/
def Sc418 (k : Nat) (K Kc : Nat) : Prop :=
  Placed code k → Heq → Hax → Hfr → ∀ m, X86.Pilot.ADDefs.Pre K Kc m →
    StepOk stepX (RetQ (Post K) m) (cutc418 k K Kc m) [cutc418 k K Kc m, cutc447 k K Kc m]

end

end

end X86.Auto.ADS
