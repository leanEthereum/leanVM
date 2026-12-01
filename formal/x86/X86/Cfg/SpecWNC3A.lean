module

public import X86.Cfg.SpecWNC3Kit

/-!
# `product::polynomial`'s pool task, every step's writes confined: the prologue, the exit, the sums' block

The pilot's `entry`, `exit`, `istep` over `wstepX Alloc.Reg (Wt m)`: the walks write the pushes (`covSA`) or the frame
(`covF`); `posix_memalign` its stack and the result word (`hWp`).
-/

namespace X86.Pilot.NC3Entry

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-! ## The exitW -/

end

end

end X86.Pilot.NC3Entry

namespace X86.Pilot.NC3Item

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry

@[expose] public section

section
variable [AllocModel] [XHostV]

end

end

end X86.Pilot.NC3Item
