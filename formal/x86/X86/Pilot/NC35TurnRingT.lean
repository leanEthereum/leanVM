module

public import X86.Pilot.NC35TurnRingT471
public import X86.Pilot.NC35TurnRingT484
public import X86.Pilot.NC35TurnRingT490
public import X86.Pilot.NC35TurnRingT537
public import X86.Pilot.NC35TurnRingTF
public import X86.Pilot.NC35TurnRingTT2
public import X86.Pilot.NC35TurnRingT578
public import X86.Pilot.NC35TurnRingT588

/-!
# `Terms::project`'s pool task (`New_call_35`): a ring's turn

`RingTurnOk` (471 to 471 or 592): `e_hi[h]` read (`step471`); if nonzero, the mass (`step484`); if the run had no
fold, `transpose_bits` and `memset` (`step490`), the fold (`step537`, `fold`), its copies (`step562`, `step568`),
the run's fold written (`step572`) and the registers reloaded (`step578`); then the back edge (`step588`).
-/

namespace X86.Pilot.NC35TurnRingT

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35TurnDefs
open X86.Pilot.NC35TurnRingT471 X86.Pilot.NC35TurnRingT484 X86.Pilot.NC35TurnRingT490 X86.Pilot.NC35TurnRingT537
open X86.Pilot.NC35TurnRingTF X86.Pilot.NC35TurnRingTT X86.Pilot.NC35TurnRingTT2 X86.Pilot.NC35TurnRingT578
open X86.Pilot.NC35TurnRingT588

@[expose] public section

variable [AllocModel] [XHost]

/-- **A ring's turn.** -/
theorem ringTurnOk {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : RingTurnOk k := by
  intro m hpre hP t h d0 A b st hL
  refine X86.Eventually.bind (step471 hp hpre hP st hL) fun s1 h1 => ?_
  rcases h1 with h1 | h1
  · refine X86.Eventually.bind (step484 hp hpre s1 h1) fun s2 h2 => ?_
    rcases h2 with h2 | h2
    · exact step588 hp hpre s2 h2
    · refine X86.Eventually.bind (step490 hp hms hpre s2 h2) fun s3 h3 => ?_
      refine X86.Eventually.bind (step537 hp hpre hP s3 h3) fun s4 h4 => ?_
      refine X86.Eventually.bind (fold hp hpre hP 64 0 rfl s4 h4) fun s5 h5 => ?_
      refine X86.Eventually.bind (step562 hp hmc hpre s5 h5) fun s6 h6 => ?_
      refine X86.Eventually.bind (step568 hp hmc hpre s6 h6) fun s7 h7 => ?_
      refine X86.Eventually.bind (step572 hp hmc hpre s7 h7) fun s8 h8 => ?_
      refine X86.Eventually.bind (step578 hp hpre hP s8 h8) fun s9 h9 => ?_
      exact step588 hp hpre s9 h9
  · exact step588 hp hpre s1 h1

end

end X86.Pilot.NC35TurnRingT
