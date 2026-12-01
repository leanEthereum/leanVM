module

public import X86.Cfg.SpecWNC3A

/-!
# `product::polynomial`'s pool task, every step's writes confined: `memset`, `block`, the output

The pilot's `astep`, `mstep`, `bstep`, `nstep` over `wstepX Alloc.Reg (Wt m)`: `memset` the fresh block and its stack
(`hWs`), `block` nothing, the last walk slot `i` (`covO`).
-/

namespace X86.Pilot.NC3Zero

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item

@[expose] public section

section
variable [AllocModel] [XHostV]

end

end

end X86.Pilot.NC3Zero

namespace X86.Pilot.NC3Block

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero

@[expose] public section

section
variable [AllocModel] [XHostV]

end

end

end X86.Pilot.NC3Block

namespace X86.Pilot.NC3Out

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3Done

@[expose] public section

section
variable [AllocModel] [XHostV]

end

end

end X86.Pilot.NC3Out
