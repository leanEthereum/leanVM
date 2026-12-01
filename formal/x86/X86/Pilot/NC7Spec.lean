module

public import X86.Pilot.NC7Steps22

/-!
# `New_call_7`'s contract

The entry (`entry`), the tasks (`tasks`), the exit (`exit`): `Spec ... PreA Post`, given the allocator's contracts,
`transpose64`'s, and `RoundOk` (one round's body, from 314 to 306).
-/

namespace X86.Pilot.NC7Spec

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1
  X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps11 X86.Pilot.NC7Steps22

@[expose] public section

variable [XHostV] [AllocModel]

end

end X86.Pilot.NC7Spec
