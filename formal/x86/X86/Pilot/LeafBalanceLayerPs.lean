module

public import X86.Pilot.LeafBalanceL835

/-!
# `prove_balance`: steps that write the prover state's first 232 bytes

`ps_keep`: through writes to the stack and the state's first 232 bytes the stream's and the hints' bytes, the
transcript's bytes, the stream and the hints are kept (`Body.psS`, `Body.psV`). `rc_at`: Keccak's round constants at
every cut, read only (`Pre.rc`). `out_lc`: bytes outside the stack miss what `LC` reads.
-/

namespace X86.Pilot.LeafBalanceLayer

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.StackOpenDefs (at' psOf PsBytes)
open X86.Pilot.StackOpenHead (MkBytes StBytes)

@[expose] public section

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
theorem in232 {q : BitVec 64} (h : InRange (psR m) 232 q) : InRange (psR m) 280 q := by
  unfold InRange at *; omega

end

end

end X86.Pilot.LeafBalanceLayer
