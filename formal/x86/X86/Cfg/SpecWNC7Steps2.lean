module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Steps2
public import X86.Cfg.SpecWNC7Steps1

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7Steps2`

`entry` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Steps2

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Inv1
  X86.Pilot.NC7Steps1
open X86.Cfg

section
variable [AllocModel] [XHostV]

end

end X86.Pilot.NC7Steps2

end
