module

public import X86.Pilot.T0DispRel

/-!
# Thread 0's relation with its bytes

`RelV e fs N s x`: `Rel0` for some bytes `V` (`V` grows at allocator calls). The lift over it is `T0Full.t0_full`.
-/

namespace X86.Pilot.T0LiftMain

open Std X86 X86.End X86.Conc X86.Conc.Rel X86.Pilot.DispatchKit X86.Pilot.PoolEnd X86.Pilot.T0Lift
  X86.Pilot.T0Rel X86.Pilot.T0Bridge X86.Pilot.T0Disp X86.Pilot.T0DispRel

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **Thread 0's relation, some bytes `V`.** -/
def RelV (e : Env) (fs : BitVec 64) (N : DataMem) (s : MachineState)
    (x : CState × Ghost) : Prop := ∃ V, Rel0 e fs N V s x

end

end

end X86.Pilot.T0LiftMain
