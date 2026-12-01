module

public import X86.Pilot.EqSumsS180
public meta import X86.Code.F.Multilinear_eq_sums_30834eaa
public meta import X86.Sym

/-!
# `multilinear::eq_sums` with no column

`vec![ZERO; 0]` allocates nothing: past `dispatch`, `w102` stores the dangling sums' vector (8) and reaches 134
(`s102Ok`). `z134Ok`: walk `w134` (`cols = 0`: `memset` skipped) to 181. `z181Ok`: walk `w181` (`rows ≤ hi.len()`)
to the skip loop's head, slot 0. `z221Ok`: walk `w221` over slot `b` (its capacity zero: the `free` refuted) to the
next slot, or past the last to 184 with nothing to sum.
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
