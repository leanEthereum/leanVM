module

public import X86.Pilot.NC35TurnLoop
public import X86.Pilot.NC35TurnTail
public import X86.Pilot.NC35TurnRing0
public import X86.Pilot.NC35TurnPat0
public import X86.Pilot.NC35TurnPfx4

/-!
# `Terms::project`'s pool task (`New_call_35`): the `h` loop's turn

`HTurnOk` from the parts still open: the block (`BlkOk`), a pattern's turn (`PatTurnOk`) and a ring's turn
(`RingTurnOk`); `feed`'s prefix (given `end_run` and `memcpy`), the loops' entries and the turn's end are proved.
-/

namespace X86.Pilot.NC35TurnMain

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35TurnDefs

@[expose] public section

variable [AllocModel] [XHost]

/-- **One turn of the `h` loop**, from the parts still open. -/
theorem hTurnOk {k : Nat} (hp : Placed code k)
    (hend : Spec (Labels.label NC35TurnPfx4.endL) EndRun.Pre EndRun.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) (hb : BlkOk k) (hpt : PatTurnOk k)
    (hrt : RingTurnOk k) : HTurnOk k :=
  NC35TurnLoop.hTurnOk hb (NC35TurnPfx4.pfxOk hp hend hmc) (NC35TurnPat0.patInOk hp) hpt
    (NC35TurnRing0.ringInOk hp) hrt (NC35TurnTail.tailOk hp)

end

end X86.Pilot.NC35TurnMain
