module

public import X86.Pilot.NC7Steps21
public import X86.Pilot.NC7RgTask

/-!
# `New_call_7`'s entry and task end, the exit only after the range's last task

`t44E`: `NC7Steps21.t44` with `g + 1 = eOf m` at the exit (the walk's exit leaf has it); `entryE`: `NC7Rg.entryRg`
with the range empty at the exit. `t44SE`, `taskRgE`:
`NC7Rg.t44S` and `NC7Rg.taskRg` carrying it.
-/

namespace X86.Pilot.LBN7

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps16
  X86.Pilot.NC7Steps17 X86.Pilot.NC7Steps19 X86.Pilot.NC7Facts3 X86.Pilot.NC7Steps21

@[expose] public section

variable [XHostV] [AllocModel]

/-! ## The entry -/

section
open X86.Pilot.NC7Facts1 X86.Pilot.NC7Steps6 X86.Pilot.NC7Rg

end

open X86.Pilot.RegSnap X86.Pilot.NC7Rg X86.Pilot.NC7Steps6 X86.Pilot.NC7Steps11 X86.Pilot.NC7Steps15
  X86.Pilot.NC7Steps22 X86.Pilot.NC7Round1

variable {k : Nat} {M : MachineData} {g : Nat} {sP uP oP : BitVec 64}

end

end X86.Pilot.LBN7
