module

public import X86.Pilot.CovStep46
public import X86.Pilot.CovStep64
public import X86.Pilot.CovStep84
public import X86.Pilot.CovStep90
public import X86.Pilot.CovStep101
public import X86.Pilot.CovStep122
public import X86.Pilot.CovStep143

/-!
# `coverage::sorted_firsts`: the merge passes

The loops, innermost first, each by its measure: the comparison (`cmpLoop`, the bytes left), a block's slots
(`slotLoop`, `hi` minus the slot), a pass's blocks (`blockLoop`, the blocks left), the passes (`passLoop`, `n - w`):
from a pass's head to `free`'s return with the sorted order.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill


@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData}

/-- The slot's measure. -/
abbrev slotM (g : Nat → BitVec 64) : Nat := (g 42).toNat - slotOf g

end

end

end X86.Pilot.CovPass
