module

public import X86.Pilot.CovAdvKit

/-!
# `coverage::sorted_firsts`: a slot written

`step90` (`step136`): `src[i]` (`src[j]`) to the slot, `i` (`j`) one more (`adv_left`, `adv_right`); then the next
slot, or at the block's end (RAX reaching RBX, `end_iff`) the block done with the merge spent.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill


@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

end

end

end X86.Pilot.CovPass
