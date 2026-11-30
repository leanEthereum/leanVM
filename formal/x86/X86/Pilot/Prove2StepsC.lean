module

public import X86.Pilot.Prove2XiB

/-!
# `StableProver::prove`: the steps left, over the proved callees' contracts

`StepsC`: the steps not proved yet, each over `Prove2Calls.Calls` (a step's other callees, without a contract yet,
are its own hypotheses where it is proved), the first as the call's step `ExecCallOk` (the rest of `ExecOk` is
`Prove2Exec0.w0Step`). `XiOk` is `Prove2XiB.xiOk`. `specC`: the contract from them, for at least 656 bytes of the
callees' stack.
-/

namespace X86.Pilot.Prove2StepsC

open X86 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.Prove2Model X86.Pilot.Prove2Defs
  X86.Pilot.Prove2Cuts X86.Pilot.Prove2Exec0 X86.Pilot.Prove2Calls

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The steps not proved yet**, over the proved callees' contracts; the first is `execute_scalars`' call alone. -/
structure StepsC (C : Callees) (R : Rep C) (K k : Nat) : Prop where
  exec : ExecCallOk C R K k
  layout : Calls → LayoutOk C R K k
  build : Calls → BuildOk C R K k
  commit : Calls → CommitOk C R K k
  balance : Calls → BalanceOk C R K k
  table : Calls → TableOk C R K k
  claims : Calls → ClaimsOk C R K k
  keccak : Calls → KeccakOk C R K k
  open_ : Calls → OpenOk C R K k
  fin : Calls → FinOk C R K k

/-- **`prove`'s contract** from the steps left and the proved callees' contracts. -/
theorem specC {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed X86.Code.F.Prove_2.code k) (hK : 656 ≤ K)
    (hc : Calls) (hs : StepsC C R K k) : Spec (Host.addrOf k) (Pre C R K) (Post C R K) :=
  Prove2Spec.spec ⟨execOk_of hp (by omega) hs.exec, hs.layout hc, hs.build hc, hs.commit hc, hs.balance hc,
    Prove2XiB.xiOk hp hK hc, hs.table hc, hs.claims hc, hs.keccak hc, hs.open_ hc, hs.fin hc⟩

end

end

end X86.Pilot.Prove2StepsC
