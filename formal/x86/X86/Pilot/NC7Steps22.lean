module

public import X86.Pilot.NC7Steps21

/-!
# `New_call_7`: a task, and the tasks

`RoundOk`: one round's body, from the round head (314) with `r` to the latch (306) with `r` done; with it the rounds
(`rounds`, to 44), a task (`task`, from its head to the next task's head or the exit) and the tasks (`tasks`).
-/

namespace X86.Pilot.NC7Steps22

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Model X86.Pilot.NC7Inv1
  X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps6
  X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps11 X86.Pilot.NC7Steps15 X86.Pilot.NC7Steps16 X86.Pilot.NC7Steps18
  X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps20 X86.Pilot.NC7Steps21

@[expose] public section

variable [XHostV] [AllocModel]

/-- One round's body: from the round head with `r` to the latch with round `r` done. -/
def RoundOk (k : Nat) (m : MachineData) : Prop :=
  ∀ g sP uP oP r st, H314 k m g sP uP oP r st → Eventually (stepX) (N306 k m g sP uP oP r) st

end

end X86.Pilot.NC7Steps22
