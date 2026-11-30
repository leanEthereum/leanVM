module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnBlk
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
public import X86.Cfg.SpecWNC35BodyPre8
public import X86.Cfg.SpecWNC35BodyPre9
public import X86.Cfg.SpecWNC35BodyTask
public import X86.Cfg.SpecWNC35TurnBlkFold
public import X86.Cfg.SpecWNC35TurnBlkHead
public import X86.Cfg.SpecWNC35TurnBlkLanes
public import X86.Cfg.SpecWNC35TurnBlkMid
public import X86.Cfg.SpecWNC35TurnBlkMid2
public import X86.Cfg.SpecWNC35TurnBlkStack

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnBlk`

`blkOk` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnBlk

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35TurnDefs
open X86.Pilot.NC35TurnBlkHead X86.Pilot.NC35TurnBlkLanes X86.Pilot.NC35TurnBlkMid X86.Pilot.NC35TurnBlkMid2
open X86.Pilot.NC35TurnBlkStack X86.Pilot.NC35TurnBlkFold
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **`sequences.block`** (134 to 234), from the callees' contracts. -/
theorem blkOkW {k : Nat} (hp : Placed code k) (hr8 : SpecWX Alloc.Reg (Labels.label r8L) WhirRow8.Pre
    WhirRow8.Wt WhirRow8.Post)
    (hr16 : SpecWX Alloc.Reg (Labels.label r16L) WhirRow.Pre WhirRow.Wt WhirRow.Post)
    (hxa : SpecWX Alloc.Reg (Labels.label xaL) XmulXAt.Pre XmulXAt.Wt XmulXAt.Post)
    (hxa2 : SpecWX Alloc.Reg (Labels.label xa2L) XmulXAtF128.Pre XmulXAtF128.Wt XmulXAtF128.Post)
    (hmc : SpecWX Alloc.Reg (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post) : BlkOkW k :=
  fun _ hpre hP _ _ _ _ st hA => Eventually.bindWX (headW hp hr8 hpre hP st hA) fun st1 h1 =>
    h1.elim (fun h1 => lanesW hp hms hmc hpre hP st1 h1) fun h1 =>
      Eventually.bindWX (from150W hp hr8 hpre hP st1 h1) fun st2 h2 =>
        h2.elim (fun h2 => loop165W hp hxa hpre hP st2 h2) fun h2 =>
          Eventually.bindWX (from197W hp hr16 hpre hP st2 h2) fun st3 h3 => loop212W hp hxa2 hpre hP st3 h3

end

end X86.Pilot.NC35TurnBlk

end
