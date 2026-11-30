module

public import X86.Pilot.NC3BodyS298Call
public import X86.Pilot.NC3BodyS298Next

/-!
# `product::polynomial`'s pool task (`New_call_3`): the `map_sums`' step

`s298`: `map_sums` number `v` (`NC3BodyS298Call.astep`), then the next or the weight (`NC3BodyS298Next.bstep`), under
the body's precondition's `BPS298` part.
-/

namespace X86.Pilot.NC3BodyS298

open X86.Sym X86.Code.F.New_call_3 X86.Pilot.NC3Model X86.Pilot.NC3BodyModel X86.Pilot.NC3BodyIface
open X86.Pilot.NC3BodyS298Defs

@[expose] public section

variable [AllocModel] [XHost]

/-- **`map_sums` number `v`**, then the next or, after the last, the weight. -/
theorem s298 {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label msL) MapSums.Pre MapSums.Post)
    {BP : MachineData → Prop} (hb : ∀ m, BP m → BPS298 m) : S298 k BP := fun m hpre hbp _ _ _ _ _ _ st hH =>
  Eventually.bind (NC3BodyS298Call.astep hp hms hpre (hb m hbp) st hH) fun st1 h1 =>
    NC3BodyS298Next.bstep hp hpre (hb m hbp) st1 h1

end

end X86.Pilot.NC3BodyS298
