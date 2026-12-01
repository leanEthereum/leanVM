module

public import X86.Pilot.NC7Steps19

/-!
# `New_call_7`: from the round latch (306) to the round head or past the two `free`s (`n306`)
-/

namespace X86.Pilot.NC7Steps20

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps16
  X86.Pilot.NC7Steps17 X86.Pilot.NC7Steps19 X86.Pilot.NC7Facts3

@[expose] public section

variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
theorem last_le (m : MachineData) : lastOf m ≤ 24 := by
  unfold lastOf
  split <;> omega

end

end X86.Pilot.NC7Steps20
