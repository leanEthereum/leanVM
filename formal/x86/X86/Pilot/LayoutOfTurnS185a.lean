module

public import X86.Pilot.LayoutOfTurnKit6

/-!
# `cpu::layout::layout_of`: the swap, the walk

From after the last flush (185) to the count columns' `__rust_alloc(24 n, 8)` (`walk185`): the push side's header
copied to frame 32, the pulled side's to 80 (through the scratch at 368), the count `n` from the switch tables.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (T185 ok185 kE kS kE_ok kS_ok famW nCc ccE ccS ralL tc3)
open X86.Code.F.Layout_layout_of_b7fbef7d (code jumps)

@[expose] public section

variable [XHostV] [AllocModel]

/-- What the swap's walk writes: below the frame, 32 to 56, 80 to 104, 368 to 416. -/
def X185 (m : MachineData) (a : BitVec 64) : Prop :=
  ((F m).toNat - 8 ≤ a.toNat ∧ a.toNat < (F m).toNat) ∨
    ((F m).toNat + 32 ≤ a.toNat ∧ a.toNat < (F m).toNat + 56) ∨
    ((F m).toNat + 80 ≤ a.toNat ∧ a.toNat < (F m).toNat + 104) ∨
    ((F m).toNat + 368 ≤ a.toNat ∧ a.toNat < (F m).toNat + 416)

end

end X86.Pilot.LayoutOf
