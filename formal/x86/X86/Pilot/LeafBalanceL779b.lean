module

public import X86.Pilot.LeafBalanceL779Kit

/-!
# `prove_balance`: the tops popped, after `memcpy` (`popped`)

From what the walk and `memcpy` leave (the point's pointer and capacity at 88 and 128, the step at 136, each level's
length less one, each top's six words at `400 + 48 t`), writes to the stack only: `A835`. Each top moves from its
levels' block to the frame (`LvAt.move`), each levels' vector is cut to its first `n` (`LevelsAt.take`), and the owned
blocks are those of the entry rearranged (`levBlks_pop`).
-/

namespace X86.Pilot.LeafBalanceLayer

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

theorem flat3 {β : Type} (f : Nat → List β) : (List.range 3).flatMap f = f 0 ++ (f 1 ++ f 2) := by
  simp [List.range_succ]

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat}

/-- Tree `t`'s top. -/
def topA (d : DataMem) (m : MachineData) (t : Nat) : BitVec 64 :=
  at' (ptrAt d (fa m (1728 + 24 * t))) (48 * (lenAt d (fa m (1728 + 24 * t)) - 1))

/-- The blocks a layer's cut owns. -/
def cgBlks (d : DataMem) (m : MachineData) (c : BitVec 64) : List (BitVec 64 × Nat) :=
  treeBlks d (fa m 2080) ++ (word d (fa m 16), 16 * c.toNat) ::
    (List.range 3).flatMap fun t => levBlks d (fa m (1728 + 24 * t))

omit [XHostV] [AllocModel] in
theorem mem_cg_lev {d : DataMem} {m : MachineData} {c : BitVec 64} {t : Nat} (ht : t < 3) {r : BitVec 64 × Nat}
    (h : r ∈ levBlks d (fa m (1728 + 24 * t))) : r ∈ cgBlks d m c :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, h⟩))

end

end

end X86.Pilot.LeafBalanceLayer
