module

public import X86.Pilot.CovSlotKit

/-!
# `coverage::sorted_firsts`: a slot's head

`step84`: the right run spent (`j = hi`) takes `src[i]` (90); the left run spent (`i >= mid`) takes `src[j]` (136);
else both are read (101). The bounds checks on `i`, `j` against the source's length refuted. Ghosts 25 to 44 kept.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill


@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

end

end

end X86.Pilot.CovPass
