module

public import X86.Pilot.NC7Round2h
public import X86.Pilot.NC7Round3
public import X86.Pilot.NC7Round4
public import X86.Pilot.NC7Round5

/-!
# `New_call_7`: θ, ρ and π of a round (`roundA`)
-/

namespace X86.Pilot.NC7Round6

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2
  X86.Pilot.NC7Round1 X86.Pilot.NC7Round2h X86.Pilot.NC7Round3 X86.Pilot.NC7Round4 X86.Pilot.NC7Round5

@[expose] public section

variable [XHost] [AllocModel]

/-- **θ, ρ and π** (`RoundA`): from the round head to the latch, to 533, or to χ's head. -/
theorem roundA {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    {m : MachineData} (hpre : PreR m) : RoundA k m := fun g sP uP oP r st hH =>
  Eventually.bind (h314 hp hpre hms st hH) fun s1 h1 => by
    rcases h1 with h | h | h
    · exact .done _ (.inl h)
    · exact .done _ (.inr (.inl h))
    · exact Eventually.bind (cx hp hpre hms s1 h) fun s2 h2 =>
        Eventually.bind (dx hp hpre s2 h2) fun s3 h3 =>
        Eventually.mono (px hp hpre s3 h3) fun _ h4 => .inr (.inr h4)

end

end X86.Pilot.NC7Round6
