module

public import X86.Auto.ADSCalls
public import X86.Auto.Split
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Auto.ADSInvc304
public import X86.Auto.ADSInvc447
public import X86.Auto.ADSInvc418

/-!
`Deferred_aggregate_deferred_claims_4926358f`: the step from cut `c304`
(directive 304) to `c447`, `c418`: 111 instructions (directives 304 to 545), 7 calls, 1 inner back edges.
-/

namespace X86.Auto.ADS

open X86 X86.Sym X86.Auto.Split X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The step from `c304`.** Calls: `H0PH6o_3isa6prover6Prover8dot_rows0EB1q_`,
    `5alloc6GlobalECs7AEUeLLfiuW_10stable_pcs`, `primitives11multilinear15eq_table_serial`,
    `an_vm_core3cpu9to_scalarEE9from_iterB48_`, `free`. -/
def Sc304 (k : Nat) (K Kc : Nat) : Prop :=
  Placed code k → Hfe → Heq → Hfi → Hfr → Hdr → ∀ m, X86.Pilot.ADDefs.Pre K Kc m →
    StepOk stepX (RetQ (Post K) m) (cutc304 k K Kc m) [cutc447 k K Kc m, cutc418 k K Kc m]

end

end

end X86.Auto.ADS
