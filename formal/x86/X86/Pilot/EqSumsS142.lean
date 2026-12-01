module

public import X86.Pilot.EqSumsS134
public meta import X86.Code.F.Multilinear_eq_sums_30834eaa
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: into the combine loop

`s142Ok`: walk `w142` (`rows ≤ hi.len()`: the skip of the loop refuted) to the head, block 0. `s152Ok`: walk `w152`
over block `b`'s header (its length `cols`, not zero) to the XOR loop's head, slot 0.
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
