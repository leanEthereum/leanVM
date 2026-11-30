module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnMain
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
public import X86.Cfg.SpecWNC35BodyPre8
public import X86.Cfg.SpecWNC35BodyPre9
public import X86.Cfg.SpecWNC35BodyTask
public import X86.Cfg.SpecWNC35TurnLoop
public import X86.Cfg.SpecWNC35TurnPat0
public import X86.Cfg.SpecWNC35TurnPfx1
public import X86.Cfg.SpecWNC35TurnPfx2
public import X86.Cfg.SpecWNC35TurnPfx4
public import X86.Cfg.SpecWNC35TurnRing0
public import X86.Cfg.SpecWNC35TurnTail

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnMain`

`hTurnOk` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnMain

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35TurnDefs
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **One turn of the `h` loop**, from the parts still open. -/
theorem hTurnOkW {k : Nat} (hp : Placed code k)
    (hend : SpecWX Alloc.Reg (Labels.label NC35TurnPfx4.endL) EndRun.Pre EndRun.Wt EndRun.Post)
    (hmc : SpecWX Alloc.Reg (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) (hb : BlkOkW k)
        (hpt : PatTurnOkW k)
    (hrt : RingTurnOkW k) : HTurnOkW k :=
  NC35TurnLoop.hTurnOkW hb (NC35TurnPfx4.pfxOkW hp hend hmc) (NC35TurnPat0.patInOkW hp) hpt
    (NC35TurnRing0.ringInOkW hp) hrt (NC35TurnTail.tailOkW hp)

end

end X86.Pilot.NC35TurnMain

end
