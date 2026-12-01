module

public import X86.Pilot.LayoutOfMidPreKit

/-!
# `cpu::layout::layout_of`: `table_blocks`' precondition at each call

At a call (`TBc`): `table_blocks`' arguments as the frame and the side's headers (`tbView`), its precondition with
trees of depth at most 8 (`tbPre`), each coordinate it decodes the side's (`tbCoord`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc)

@[expose] public section

variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
/-- `table_blocks`' decoding of a coordinate: the one there. -/
theorem cOf_eq {md : MachineData} {i j : Nat} {Y : BitVec 64 → Prop} {c : Coord}
    (h : CoordAt md.dmem Y (TableBlocks.cp md i j) c) : TableBlocks.cOf md i j = c := by
  have hex : ∃ c, CoordAt md.dmem (fun _ => True) (TableBlocks.cp md i j) c := ⟨c, h.mono fun _ _ => trivial⟩
  unfold TableBlocks.cOf
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).unique h

end

end X86.Pilot.LayoutOf
