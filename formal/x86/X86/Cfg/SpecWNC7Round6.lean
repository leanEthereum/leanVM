module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Round6
public import X86.Cfg.SpecWNC7Round1
public import X86.Cfg.SpecWNC7Round2
public import X86.Cfg.SpecWNC7Round2h
public import X86.Cfg.SpecWNC7Round3
public import X86.Cfg.SpecWNC7Round4
public import X86.Cfg.SpecWNC7Round5
public import X86.Cfg.SpecWNC7Spec
public import X86.Cfg.SpecWNC7Steps1
public import X86.Cfg.SpecWNC7Steps10
public import X86.Cfg.SpecWNC7Steps11
public import X86.Cfg.SpecWNC7Steps12
public import X86.Cfg.SpecWNC7Steps13
public import X86.Cfg.SpecWNC7Steps14
public import X86.Cfg.SpecWNC7Steps15
public import X86.Cfg.SpecWNC7Steps16
public import X86.Cfg.SpecWNC7Steps17
public import X86.Cfg.SpecWNC7Steps18
public import X86.Cfg.SpecWNC7Steps2
public import X86.Cfg.SpecWNC7Steps20
public import X86.Cfg.SpecWNC7Steps21
public import X86.Cfg.SpecWNC7Steps22
public import X86.Cfg.SpecWNC7Steps3
public import X86.Cfg.SpecWNC7Steps5
public import X86.Cfg.SpecWNC7Steps6
public import X86.Cfg.SpecWNC7Steps7
public import X86.Cfg.SpecWNC7Steps9

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7Round6`

`roundA` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Round6

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2
  X86.Pilot.NC7Round1 X86.Pilot.NC7Round2h X86.Pilot.NC7Round3 X86.Pilot.NC7Round4 X86.Pilot.NC7Round5
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **θ, ρ and π** (`RoundA`): from the round head to the latch, to 533, or to χ's head. -/
theorem roundAW {k : Nat} (hp : Placed code k) (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre
    Memset.Wt Memset.Post)
    {m : MachineData} (hpre : PreR m) : RoundAW k m := fun g sP uP oP r st hH =>
  Eventually.bindWX (h314W hp hpre hms st hH) fun s1 h1 => by
    rcases h1 with h | h | h
    · exact .done _ (.inl h)
    · exact .done _ (.inr (.inl h))
    · exact Eventually.bindWX (cxW hp hpre hms s1 h) fun s2 h2 =>
        Eventually.bindWX (dxW hp hpre s2 h2) fun s3 h3 =>
        Eventually.monoWX (pxW hp hpre s3 h3) fun _ h4 => .inr (.inr h4)

end

end X86.Pilot.NC7Round6

end
