module

public import X86.Pilot.CovKit
public import X86.Pilot.CovArith

/-!
# `coverage::sorted_firsts`: what a walk of the passes keeps

`pb_frame`: a walk writing only the frame keeps `PB` (its ghosts 25 to 31 kept) and both blocks' words.
`pb_slot`: one writing the frame and the destination's slot keeps `PB`, the source's words and the destination's
words other than the slot's.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

omit [XHostV] in
/-- `PB`'s fields over other ghosts and memory, the blocks and the claims given. -/
theorem pb_of {g' : Nat → BitVec 64} {d d' : MachineData} (hpb : PB m0 g d) (he : ∀ j, 25 ≤ j → j ≤ 31 → g' j = g j)
    (hk : Keep m0 d') (hs : HeapBlk m0 (g 25) (nOf m0 * 8) d') (ht : HeapBlk m0 (g 26) (nOf m0 * 8) d')
    (hc : ClKept m0 d') : PB m0 g' d' := by
  refine ⟨hk, ?_, ?_, hc, hpb.n2, hpb.nlt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he 25 (by decide) (by decide)]; exact hs
  · rw [he 26 (by decide) (by decide)]; exact ht
  · rw [he 27 (by decide) (by decide)]; exact hpb.e27
  · rw [he 28 (by decide) (by decide)]; exact hpb.e28
  · rw [he 29 (by decide) (by decide)]; exact hpb.e29
  · rw [he 30 (by decide) (by decide)]; exact hpb.e30
  · rw [he 31 (by decide) (by decide)]; exact hpb.e31

end

end

end X86.Pilot.CovPass
