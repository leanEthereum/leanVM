module

public import X86.Pilot.LeafBalanceLayerFW
public import X86.Pilot.LeafBalanceW5

/-!
# `prove_balance`: the spare buffers and `grind(0)` (835 to 850, `L835`)

Walk `w835` writes the three spare buffers (frame 544 to 616: capacity 0, pointer 8, length 0) and calls
`grind(ps, 0)`, which writes 648 bytes below the call's return slot and nothing else: `LC` kept (`LC.keep`), the
prover state's bytes and the transcript unchanged.
-/

namespace X86.Pilot.LeafBalanceLayer

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceW5 X86.Code.F.Leaf_prove_balance_bdf7219a
open X86.Pilot.StackOpenDefs (at' psOf PsBytes)

@[expose] public section

theorem b0_off (m : MachineData) {o : Nat} (h : 32 ≤ o) : b0 m + BitVec.ofNat 64 o = fa m (o - 32) := by
  obtain ⟨j, rfl⟩ : ∃ j, o = 32 + j := ⟨o - 32, by omega⟩
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, b0_add, Nat.add_sub_cancel_left]
  rfl

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat}

end

end

end X86.Pilot.LeafBalanceLayer
