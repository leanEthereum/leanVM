module

public import X86.Pilot.LeafBalanceLayerKit

/-!
# `prove_balance`: the frame and the bytes a step writes

Region 0 of every walk is the frame from `b0 m = B m - 32` (2400 bytes), mapped (`frame_ok`). `FW m lim`: the bytes a
walk writes in region 0 (`frR`'s ranges); `limOk lim` (decided) puts them in the stack, apart from what `LC` reads,
the fixed words and the saves (`fw_*`). `BW`: the stack's bytes below the frame, where the callees write (`bw_*`).
-/

namespace X86.Pilot.LeafBalanceLayer

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr

@[expose] public section

/-- Region 0's base. -/
def b0 (m : MachineData) : BitVec 64 := B m - BitVec.ofNat 64 32

theorem b0_add (m : MachineData) : b0 m + BitVec.ofNat 64 32 = B m := below_add _ _

/-- The offsets (from `b0`) a walk must not write: what `LC` reads, the fixed words. -/
def avoidL : List (Nat × Nat) :=
  [(112, 136), (160, 176), (432, 576), (1760, 1832), (2112, 2376), (80, 88), (176, 192), (400, 408), (656, 664)]

/-- A walk's write ranges in region 0: in the frame, above the return slot, missing `avoidL`. -/
def limOk (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun p => p.1 == 0 && decide (24 ≤ p.2.1) && decide (p.2.2 ≤ 2400) &&
    avoidL.all fun r => decide (p.2.2 ≤ r.1) || decide (r.2 ≤ p.2.1)

theorem limOk_mem {lim : List (Nat × Nat × Nat)} (h : limOk lim = true) {p : Nat × Nat × Nat} (hp : p ∈ lim) :
    24 ≤ p.2.1 ∧ p.2.2 ≤ 2400 ∧ ∀ r ∈ avoidL, p.2.2 ≤ r.1 ∨ r.2 ≤ p.2.1 := by
  have := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
  exact ⟨this.1.1.2, this.1.2, this.2⟩

/-- The bytes a walk writes in region 0. -/
def FW (m : MachineData) (lim : List (Nat × Nat × Nat)) (q : BitVec 64) : Prop :=
  ∃ p ∈ lim, (b0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (b0 m).toNat + p.2.2

section
variable [XHostV] [AllocModel]

/-- The stack's bytes below the frame. -/
def BW (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (Stack K m).1 (Stack K m).2 q ∧ q.toNat < (B m).toNat

variable {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

end

end

end X86.Pilot.LeafBalanceLayer
