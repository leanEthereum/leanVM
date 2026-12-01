module

public import X86.Pilot.LayoutOfKappaDefs

/-!
# `cpu::layout::layout_of`: block 56 with its base

`At56` alone forgets where the kappas' block came from: the body's arrays are bytes fresh at the entry and data
memory now, which the kappas' block also is, so freeing it could not be shown to keep them. `At56'` adds the memory
`d0` of block 42 (`KFix`), at which the kappas' block was not data memory. `FinOk'` is `FinOk` from `At56'`.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

variable [XHostV] [AllocModel]

end

end X86.Pilot.LayoutOf
