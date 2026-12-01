module

public import X86.Pilot.LayoutOfTurnS245c

/-!
# `cpu::layout::layout_of`: the first `table_blocks`, the call

From past the last count column (262, `C262`) to the first `table_blocks(push, t, tau, rows, row)` (`stepT262`, to
`TB1`): the count columns' `Vec<Vec<Coord>>` header at frame 144 (`cntCs`), `&flushes` (frame 32) as the stack
argument, the arguments from the frame and `rows`.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc ccE ccS tbL T262 ok262 famW tc3)
open X86.Code.F.Layout_layout_of_b7fbef7d (code jumps)

@[expose] public section

variable [XHostV] [AllocModel]

/-- `rows`' words as at the entry. -/
theorem rows_w {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Wr m)) {t : Nat}
    (ht : t < 6) : word d (rowsP m + BitVec.ofNat 64 (8 * t)) = rowW m t := by
  unfold rowW
  refine hf.word fun i hi => ?_
  rw [off2]
  intro hx
  rcases hx with hx | hx | hx | hx
  · exact not_inRange_of_apart hpre.rO hpre.rNw hpre.oNw (by omega) hx
  · exact not_inRange_of_apart (hpre.rW.mono (Nat.le_refl _) (by omega)) hpre.rNw (hpre.wNw.mono (by omega))
      (by omega) hx
  · exact not_inRange_of_apart hpre.rG hpre.rNw AllocModel.base_nw (by omega) hx
  · have := hpre.rMap (8 * t + i) (by omega); rw [hx] at this; exact absurd this (by decide)

end

end X86.Pilot.LayoutOf
