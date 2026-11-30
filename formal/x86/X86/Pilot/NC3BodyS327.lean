module

public import X86.Pilot.NC3BodyS327Xor

/-!
# `product::polynomial`'s pool task (`New_call_3`): the sums chunks' step

`s327`: chunk `g`'s product (`NC3BodyS327Call.cstep`), then its XOR (`NC3BodyS327Xor.xstep`).
-/

namespace X86.Pilot.NC3BodyS327

open X86.Sym X86.Code.F.New_call_3 X86.Pilot.NC3Model X86.Pilot.NC3BodyModel X86.Pilot.NC3BodyIface

@[expose] public section

variable [AllocModel] [XHost]

/-- **A sums chunk**: `sums[g] ^= mul_unreduced(block[8 g ..], splat(tasks[j]))`. -/
theorem s327 {k : Nat} (hp : Placed code k) (hmu : Spec (Labels.label muL) MulUnreduced.Pre MulUnreduced.Post)
    {BP : MachineData → Prop} : S327 k BP := fun _ hpre _ _ _ _ _ _ _ st hH =>
  Eventually.bind (NC3BodyS327Call.cstep hp hmu hpre st hH) fun st1 h1 => NC3BodyS327Xor.xstep hp hpre st1 h1

end

end X86.Pilot.NC3BodyS327
