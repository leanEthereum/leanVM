module

public import X86.Auto.ADSCalls
public import X86.Auto.Split
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Auto.ADSInvc158
public import X86.Auto.ADSInvc77

/-!
`Deferred_aggregate_deferred_claims_4926358f`: the step from cut `E` (directive 0) to `c158`, `c77`: 75 instructions
(directives 0 to 76), 6 calls, 1 inner back edges.
-/

namespace X86.Auto.ADS

open X86 X86.Sym X86.Auto.Split X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The entry's step.** Calls: `sdMKr2rK1sPb_9keccak25615hash_from_state`, `_RNvCsdMKr2rK1sPb_9keccak2568keccak_f`,
    `24F128E6absorbCs7AEUeLLfiuW_10stable_pcs`, `HrTo4UN0_17stable_primitives5field5g_pow`, `memcpy`. -/
def SE (k : Nat) (K Kc : Nat) : Prop :=
  Placed code k → Hhfs → Hkf → Hmc → Hgp → Hab → ∀ m, X86.Pilot.ADDefs.Pre K Kc m →
    Eventually stepX (fun st => RetQ (Post K) m st ∨ AnyHit [cutc158 k K Kc m, cutc77 k K Kc m] st) ⟨m, Host.addrOf k⟩

end

end

end X86.Auto.ADS
