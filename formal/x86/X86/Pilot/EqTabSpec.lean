module

public import X86.Pilot.EqTabExit3
public import X86.Pilot.EqTabCalloc

/-!
# `multilinear::eq_table`: the contract

By recursion on `n` (`Spec.rec_placed`): the entry, then below 16 variables the tail jump to `eq_table_serial`, else
`low` inline, the recursive call over `r[10..]`, `malloc`, `dispatch` over `New_call_38`, both frees, the return.
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks
open X86.Code.F.Multilinear_eq_table_522dbc3e
open X86.Pilot.EqTableSerial (nOf)

@[expose] public section

section
variable [XHostV] [AllocModel]

end

end

end X86.Pilot.EqTab
