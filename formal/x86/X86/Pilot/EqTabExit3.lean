module

public import X86.Pilot.EqTabExit2

/-!
# `multilinear::eq_table`: the return

From `free(low)`'s return (`A126`): `wX` pops RBX, R12, R14, R15 and returns; `Post` from what `A126` carries.
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks
open X86.Code.F.Multilinear_eq_table_522dbc3e
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt outOf rP nOf rV lenOf szOf blk)

@[expose] public section

section
variable [XHostV] [AllocModel]

end

end

end X86.Pilot.EqTab
