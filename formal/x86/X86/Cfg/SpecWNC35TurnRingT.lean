module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnRingT
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
public import X86.Cfg.SpecWNC35BodyPre8
public import X86.Cfg.SpecWNC35BodyPre9
public import X86.Cfg.SpecWNC35BodyTask
public import X86.Cfg.SpecWNC35TurnRingT471
public import X86.Cfg.SpecWNC35TurnRingT484
public import X86.Cfg.SpecWNC35TurnRingT490
public import X86.Cfg.SpecWNC35TurnRingT537
public import X86.Cfg.SpecWNC35TurnRingT578
public import X86.Cfg.SpecWNC35TurnRingT588
public import X86.Cfg.SpecWNC35TurnRingTF
public import X86.Cfg.SpecWNC35TurnRingTT
public import X86.Cfg.SpecWNC35TurnRingTT2

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnRingT`

`ringTurnOk` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnRingT

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35TurnDefs
open X86.Pilot.NC35TurnRingT471 X86.Pilot.NC35TurnRingT484 X86.Pilot.NC35TurnRingT490 X86.Pilot.NC35TurnRingT537
open X86.Pilot.NC35TurnRingTF X86.Pilot.NC35TurnRingTT X86.Pilot.NC35TurnRingTT2 X86.Pilot.NC35TurnRingT578
open X86.Pilot.NC35TurnRingT588
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **A ring's turn.** -/
theorem ringTurnOkW {k : Nat} (hp : Placed code k) (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre
    Memset.Wt Memset.Post)
    (hmc : SpecWX Alloc.Reg (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) : RingTurnOkW k := by
  intro m hpre hP t h d0 A b st hL
  refine X86.Eventually.bindWX (step471W hp hpre hP st hL) fun s1 h1 => ?_
  rcases h1 with h1 | h1
  · refine X86.Eventually.bindWX (step484W hp hpre s1 h1) fun s2 h2 => ?_
    rcases h2 with h2 | h2
    · exact step588W hp hpre s2 h2
    · refine X86.Eventually.bindWX (step490W hp hms hpre s2 h2) fun s3 h3 => ?_
      refine X86.Eventually.bindWX (step537W hp hpre hP s3 h3) fun s4 h4 => ?_
      refine X86.Eventually.bindWX (foldW hp hpre hP 64 0 rfl s4 h4) fun s5 h5 => ?_
      refine X86.Eventually.bindWX (step562W hp hmc hpre s5 h5) fun s6 h6 => ?_
      refine X86.Eventually.bindWX (step568W hp hmc hpre s6 h6) fun s7 h7 => ?_
      refine X86.Eventually.bindWX (step572W hp hmc hpre s7 h7) fun s8 h8 => ?_
      refine X86.Eventually.bindWX (step578W hp hpre hP s8 h8) fun s9 h9 => ?_
      exact step588W hp hpre s9 h9
  · exact step588W hp hpre s1 h1

end

end X86.Pilot.NC35TurnRingT

end
