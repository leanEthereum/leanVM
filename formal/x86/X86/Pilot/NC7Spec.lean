module

public import X86.Pilot.NC7Steps22

/-!
# `New_call_7`'s contract

The entry (`entry`), the tasks (`tasks`), the exit (`exit`): `Spec ... PreA Post`, given the allocator's contracts,
`transpose64`'s, and `RoundOk` (one round's body, from 314 to 306).
-/

namespace X86.Pilot.NC7Spec

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1
  X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps11 X86.Pilot.NC7Steps22

@[expose] public section

variable [XHost] [AllocModel]

/-- **`New_call_7`'s contract**, its rounds' bodies assumed. -/
theorem spec_of {k : Nat} (hp : Placed code k)
    (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost))
    (hfr : Spec (Labels.label "free") FreePre FreePost)
    (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post) (hR : ∀ m, PreA m → RoundOk k m) :
    Spec (Host.addrOf k) PreA Post := fun m hpre =>
  Eventually.bind (entry hp hpre.toPre) fun s0 h0 =>
  Eventually.bind (tasks hp hpre (hR m hpre) hca hfr htr s0 (h0.imp (fun h => ⟨_, h⟩) id)) fun s1 h1 =>
  exit hp hpre.toPre s1 h1

end

end X86.Pilot.NC7Spec
