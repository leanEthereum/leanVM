module

public import X86.Pilot.EqSumsS102
public import X86.Pilot.NC39AKit4
public meta import X86.Code.F.Multilinear_eq_sums_30834eaa
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: the sums zeroed, to the combine loop

`s122Ok`: walk `w122`, the null trap refuted, to 134. `s134Ok`: walk `w134` (`cols ≠ 0`, so the free-only path is
refuted) to `memset(s, 0, 16 cols)`, then `A142`. `s142Ok`: walk `w142` (`rows ≤ hi.len()`) to the combine loop's
head, block 0.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums_30834eaa
open X86.Pilot.NC39Model (xv)

@[expose] public section

section
variable [XHostV] [AllocModel]

end

end

end X86.Pilot.EqSums
