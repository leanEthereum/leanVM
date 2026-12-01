module

public import X86.Pilot.IsaFromIvBack

/-!
# `Program::from`: the steps proved so far

`store`: `Steps.store` from a store (`sturn`), the last store (`slast`), `malloc(9)` (`toB`) and the walk to the IV
loop's head (`fromB`). `ivTurn`: an IV turn to the next head or the call `keccak_hash` (`ivCall`, `ivBack`).
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.MallocKit
open X86.Code.F.From_3aa22174

@[expose] public section

section
variable [AllocModel] [XHostV]

end

end

end X86.Pilot.IsaFrom
