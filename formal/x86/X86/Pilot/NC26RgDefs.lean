module

public import X86.Pilot.NC26Defs
public import X86.Pilot.NC27Defs
public import X86.Pilot.Reg0Inv

/-!
# The pool tasks of `top_layers` and `transform` keeping the registry's invariant: the contracts

`NC26.PostRg`: `New_call_26`'s postcondition with `Alloc.RegInv` kept. `NC27.PostKRg R`: `New_call_27`'s with the
registry's entries at the entry's data memory and `RegInv` kept.
-/

namespace X86.Pilot

open X86 X86.Alloc X86.AllocModel

@[expose] public section

section
variable [AllocModel]

/-- `NC26.Post`, and `RegInv` kept. -/
def NC26.PostRg (m m' : MachineData) : Prop := NC26.Post m m' ∧ (RegInv m.dmem → RegInv m'.dmem)

/-- `NC27.PostK R`, and `RegInv` kept. -/
def NC27.PostKRg (R : Nat) (m m' : MachineData) : Prop := NC27.PostK R m m' ∧ (RegInv m.dmem → RegInv m'.dmem)

end

end

end X86.Pilot
