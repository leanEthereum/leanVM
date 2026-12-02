module

public import X86.Auto.ADSCalls
public import X86.Auto.Split
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Auto.ADSInvc158
public import X86.Auto.ADSInvc279
public import X86.Auto.ADSInvc239

/-!
`Deferred_aggregate_deferred_claims_4926358f`: the step from cut `c158`
(directive 158) to `c279`, `c239`: 78 instructions (directives 158 to 238), 5 calls, 0 inner back edges.
-/

namespace X86.Auto.ADS

open X86 X86.Sym X86.Auto.Split X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The step from `c158`.** Calls: `10SequentialECs8qCRhfCNfKk_11aggregation`,
    `5alloc6GlobalECs7AEUeLLfiuW_10stable_pcs`, `_RNvCsdMKr2rK1sPb_9keccak2568keccak_f`,
    `4F128E7reserveCs7AEUeLLfiuW_10stable_pcs`, `rTo4UN0_17stable_primitives5field6powers`. -/
def Sc158 (k : Nat) (K Kc : Nat) : Prop :=
  Placed code k → Hgf → Hkf → Hrs → Hfe → Hpw → ∀ m, X86.Pilot.ADDefs.Pre K Kc m →
    StepOk stepX (RetQ (Post K) m) (cutc158 k K Kc m) [cutc279 k K Kc m, cutc239 k K Kc m]

end

end

end X86.Auto.ADS
