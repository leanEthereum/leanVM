module

public import X86.Pilot.EqSumsS184
public meta import X86.Code.F.Multilinear_eq_sums_30834eaa
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: the output and `free(hi)`

`s189Ok`: walk `w189` writes the output `{cap: cols, ptr: s, len: cols}` (`hi`'s capacity not zero: the skip
refuted), then `free(hi)` and `A199`. Past the output's write only the frame is kept (`CallFrame`), the output joining
the change.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums_30834eaa

@[expose] public section

section
variable [XHostV] [AllocModel]

end

end

end X86.Pilot.EqSums
