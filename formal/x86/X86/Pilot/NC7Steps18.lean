module

public import X86.Pilot.NC7Steps17
public import X86.Pilot.NC7Walks2
public meta import X86.Code.F.New_call_d2ffa4e2
public meta import X86.Pilot.NC7Walks
public meta import X86.Pilot.NC7Walks2
public meta import X86.Sym

/-!
# `New_call_7`: the inputs loaded (238) to the output's `calloc` (285)

With `keep` the output's `calloc(2457600, 1)`; else `24 / depth` by `DIV` at 274, then `calloc(102400 (24 / depth),
1)` (`wV`). The other leaves need `depth = 0` or `depth > 24` (`o238`).
-/

namespace X86.Pilot.NC7Steps18

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Walks2
  X86.Pilot.NC7Model X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2
  X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8
  X86.Pilot.NC7Steps16 X86.Pilot.NC7Steps17 X86.Pilot.NC7Facts3

@[expose] public section

theorem sub_val : ∀ d < 25, BitVec.ofNat 64 24 - BitVec.ofNat 64 d = BitVec.ofNat 64 (24 - d) := by
  decide +kernel

theorem len_keep {m : MachineData} (h : keepOf m = true) : lenOf m = 307200 := by
  unfold lenOf outLen
  rw [h]
  rfl

theorem len_nk {m : MachineData} (h : keepOf m = false) : lenOf m = 12800 * (24 / depthOf m) := by
  unfold lenOf outLen
  rw [h]
  rfl

variable [XHostV] [AllocModel]

/-- The walks' frame writes before the output's `calloc`: below the return address, not `keep`'s byte. -/
theorem lim3 {m : MachineData} (hpre : Pre m) :
    (∀ q, (∃ p ∈ [((0 : Nat), (0 : Nat), (8 : Nat)), (0, 32, 40), (0, 64, 72)],
      InRange (G m + BitVec.ofNat 64 p.2.1) (p.2.2 - p.2.1) q) → InRange (WB m) (WIN + 41712) q) ∧
    ¬(∃ p ∈ [((0 : Nat), (0 : Nat), (8 : Nat)), (0, 32, 40), (0, 64, 72)],
      InRange (G m + BitVec.ofNat 64 p.2.1) (p.2.2 - p.2.1) (G m + BitVec.ofNat 64 23)) := by
  refine ⟨fun q ⟨p, hp, h⟩ => ?_, fun ⟨p, hp, h⟩ => ?_⟩
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  · rcases hp with rfl | rfl | rfl
    · exact fr_in0 hpre h (by decide)
    · exact fr_in0 hpre h (by decide)
    · exact fr_in0 hpre h (by decide)
  · rcases hp with rfl | rfl | rfl
    · exact notIn_fr2 hpre (by decide) (by decide) (by decide) h
    · exact notIn_fr2 hpre (by decide) (by decide) (by decide) h
    · exact notIn_fr2 hpre (by decide) (by decide) (by decide) h

end

end X86.Pilot.NC7Steps18
