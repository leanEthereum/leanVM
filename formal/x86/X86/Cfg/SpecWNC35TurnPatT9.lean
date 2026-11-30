module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnPatT9
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
public import X86.Cfg.SpecWNC35BodyPre8
public import X86.Cfg.SpecWNC35BodyPre9
public import X86.Cfg.SpecWNC35BodyTask
public import X86.Cfg.SpecWNC35TurnPat0
public import X86.Cfg.SpecWNC35TurnPatT0
public import X86.Cfg.SpecWNC35TurnPatT1
public import X86.Cfg.SpecWNC35TurnPatT2
public import X86.Cfg.SpecWNC35TurnPatT3
public import X86.Cfg.SpecWNC35TurnPatT4
public import X86.Cfg.SpecWNC35TurnPatT6
public import X86.Cfg.SpecWNC35TurnPatT7
public import X86.Cfg.SpecWNC35TurnPatT8
public import X86.Cfg.SpecWNC35TurnPfx1

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnPatT9`

`patTurnOk` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnPatT9

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnPatT6 X86.Pilot.NC35TurnPatT8
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **A pattern's turn** (284 to 284 or 457). -/
theorem patTurnOkW {k : Nat} (hp : Placed code k)
    (hmbu : SpecWX Alloc.Reg (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS) : PatTurnOkW k :=
  fun _ hpre hP _ _ _ _ _ st hL => patTurnOkRW hp hmbu hpre hP st hL

end

end X86.Pilot.NC35TurnPatT9

end
