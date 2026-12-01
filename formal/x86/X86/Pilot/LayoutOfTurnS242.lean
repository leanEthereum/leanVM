module

public import X86.Pilot.LayoutOfTurnS227b

/-!
# `cpu::layout::layout_of`: a count column's `malloc(32)`, the call

From a count column's head (242) to its `malloc(32)` (`stepT242`, to `CM`): the return address pushed, nothing
else written.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc ccE ccS VF u242)
open X86.Code.F.Layout_layout_of_b7fbef7d (code)

@[expose] public section

variable [XHostV] [AllocModel]

end

end X86.Pilot.LayoutOf
