module

public import X86.Pilot.LeafBalancePass979K

/-!
# `prove_balance`: back from `__rust_alloc` to the pass's `dispatch` (1071 to 1095)

Walk `wY` (null refuted): the capacity at 40, the partials' pointer at 8 and in `dispatch`'s closure (672), the call's
registers. `step1071`: `A1071` to `P1095`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalancePW X86.Code.F.Leaf_prove_balance_bdf7219a
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

theorem agIn {d d' : DataMem} {m : MachineData} {o n : Nat} (h : Ag d d' (fa m o) n) (i : Nat) (hi : i + 8 ≤ n) :
    word d' (fa m (o + i)) = word d (fa m (o + i)) := by
  have := h.word (o := i) hi
  rwa [at_fa] at this

/-- The walks' words through steps keeping their four frame ranges. -/
theorem wsKeep {d d' d0 : DataMem} {m : MachineData} {L : LSt} (hw : WordsAt d (B m) (wkWs m L ++ viewWs d0 m L))
    (a1 : Ag d d' (fa m 656) 16) (a2 : Ag d d' (fa m 1088) 16) (a3 : Ag d d' (fa m 1568) 96)
    (a4 : Ag d d' (fa m 1688) 40) : WordsAt d' (B m) (wkWs m L ++ viewWs d0 m L) := by
  have hW : ∀ q ∈ wkWs m L ++ viewWs d0 m L, word d (fa m q.1) = q.2 := hw
  intro q hq
  show word _ (fa m q.1) = q.2
  refine Eq.trans ?_ (hW q hq)
  simp only [wkWs, viewWs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_range] at hq
  rcases hq with hq | ⟨t, ht, hq⟩
  · rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact agIn a1 0 (by decide)
    · exact agIn a1 8 (by decide)
    · exact agIn a2 0 (by decide)
    · exact agIn a2 8 (by decide)
    · exact agIn a4 0 (by decide)
    · exact agIn a4 8 (by decide)
    · exact agIn a4 16 (by decide)
    · exact agIn a4 24 (by decide)
    · exact agIn a4 32 (by decide)
  · rcases LeafBalanceRound.t3_cases ht with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
    · exact agIn a3 0 (by decide)
    · exact agIn a3 8 (by decide)
    · exact agIn a3 16 (by decide)
    · exact agIn a3 24 (by decide)
    · exact agIn a3 32 (by decide)
    · exact agIn a3 40 (by decide)
    · exact agIn a3 48 (by decide)
    · exact agIn a3 56 (by decide)
    · exact agIn a3 64 (by decide)
    · exact agIn a3 72 (by decide)
    · exact agIn a3 80 (by decide)
    · exact agIn a3 88 (by decide)

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

end

end

end X86.Pilot.LeafBalanceRound
