module

public import X86.Pilot.EqSumsS189
public import X86.Pilot.EqSumsS204
public import X86.Pilot.EqSumsZero

/-!
# `multilinear::eq_sums`: the contract

`spec`: `EqSumsIface.spec_of` over the steps: the entry and both calls of `eq_table`, `rows`, the `DIV`s, the slots'
`malloc`, `dispatch` over `New_call_39`, the sums' `malloc` and `memset`, the combine loop (a block's header, the XOR
loop's turn with `free(ps b)`, the next block), or with no column the skip loop, the three frees, the output and the
return.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchAlloc
open X86.Code.F.Multilinear_eq_sums_30834eaa

@[expose] public section

variable [XHostV] [AllocModel]

end

end X86.Pilot.EqSums
