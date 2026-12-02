module

public import X86.Pilot.ADCuts
public import X86.Pilot.NodeAggCallees

/-!
# `aggregate_deferred_claims` (`Deferred_aggregate_deferred_claims_4926358f`): the contract

The precondition is `ADDefs.Pre K Kc`. The postcondition is restated with the node's callee frame
(`NodeAggCallees.CPost`): the result at the least passing nonce (`ADModel.run`), every byte outside the writes
`wr` (the result's slot, the stack arguments, `sums`' header and block), the registry, the stack below the return
address and bytes not data memory as it was (the return address's bytes kept by `get?`), data memory and the registry
outside `sums`' block kept, the callee-saved registers kept. `BatchH.Post` is this frame over its own `R`.
-/

namespace X86.Auto.ADS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs
  X86.Pilot.SampleVecModel

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The function's writes: the result's slot, the stack arguments, `sums`' header and block. -/
def wr (m : MachineData) : List (BitVec 64 × Nat) := [(outOf m, 64), (rspOf m + 8#64, 16), (sv m, 24), sBlk m]

/-- The blocks it frees: `sums`'. -/
def fr (m : MachineData) : List (BitVec 64 × Nat) := [sBlk m]

/-- The result at the least passing nonce. -/
def R (m m' : MachineData) : Prop :=
  ∃ n, IsNonce (f1 (inOf m)) lamBits n ∧ OutAt m'.dmem (outOf m) (nmB m) (nsB m) (run gS (inOf m) n)

/-- **The postcondition**, in the node's callee frame. -/
abbrev Post (K : Nat) : MachineData → MachineData → Prop := NodeAggCallees.CPost K wr fr R

end

end

end X86.Auto.ADS
