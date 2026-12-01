module

public import X86.Pilot.LeafBalanceRoundFresh

/-!
# `prove_balance`: `eq_table`'s precondition at a round's calls

`etPre`: at a call from the frame's base (the return address at `B m - 8`) after a walk in the frame, with the
output a frame vector (1816 or 1840), at most 48 coordinates, `r` inside a block apart from the stack and the
registry: `EqTab.Pre D` (its stack window inside the stack, for `D + 640 ≤ K`; the tables from `Pre.tb`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes)
open X86.Pilot.EqTableSerial (nOf rP)

@[expose] public section

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K D : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
/-- An address `16 a` into a block not wrapping: its value, or the block's end at `2^64` with nothing after. -/
theorem rp_cases {pb : BitVec 64} {cap a n : Nat} (hN : NoWrap pb (16 * cap)) (h : a + n ≤ cap) :
    (pb + BitVec.ofNat 64 (16 * a)).toNat = pb.toNat + 16 * a ∨
      (n = 0 ∧ (pb + BitVec.ofNat 64 (16 * a)).toNat = 0) := by
  unfold NoWrap at hN
  by_cases hlt : pb.toNat + 16 * a < 2 ^ 64
  · exact .inl (X86.Sym.toNat_add_ofNat _ _ hlt)
  · refine .inr ⟨by omega, ?_⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

end

end

end X86.Pilot.LeafBalanceRound
