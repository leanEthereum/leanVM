module

public import X86.Pilot.NC35TurnPatT8

/-!
# `Terms::project`'s pool task (`New_call_35`): `PatTurnOk`

A pattern's turn as `NC35TurnDefs.PatTurnOk`, given `mul_base_unreduced`'s contract.
-/

namespace X86.Pilot.NC35TurnPatT

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnPatT6 X86.Pilot.NC35TurnPatT8

@[expose] public section

variable [AllocModel] [XHost]

/-- **A pattern's turn** (284 to 284 or 457). -/
theorem patTurnOk {k : Nat} (hp : Placed code k)
    (hmbu : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS) : PatTurnOk k :=
  fun _ hpre hP _ _ _ _ _ st hL => patTurnOkR hp hmbu hpre hP st hL

end

end X86.Pilot.NC35TurnPatT
