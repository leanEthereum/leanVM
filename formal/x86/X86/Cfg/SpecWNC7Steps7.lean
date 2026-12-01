module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Steps7
public import X86.Cfg.SpecWNC7Steps1
public import X86.Cfg.SpecWNC7Steps2
public import X86.Cfg.SpecWNC7Steps3
public import X86.Cfg.SpecWNC7Steps5
public import X86.Cfg.SpecWNC7Steps6

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7Steps7`

`t80`, `t178` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Steps7

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Inv1
  X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5
  X86.Pilot.NC7Steps6 X86.Pilot.NC7Facts1 X86.Pilot.NC7Facts2
open X86.Cfg

section
variable [AllocModel] [XHostV]

end

end X86.Pilot.NC7Steps7

end
