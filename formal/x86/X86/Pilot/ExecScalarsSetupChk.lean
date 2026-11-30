module

public import X86.Pilot.ExecScalarsSetupSrch
public import X86.Pilot.ExecScalarsSetupE
public import X86.Pilot.ExecScalarsSetupJ
public import X86.Pilot.ExecScalarsSetupI

/-!
# `cpu::execute::execute_scalars`: the witness names' check, proved

`check`: from the entry to 50 (`At50`), the four steps discharged.
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecScalarsCuts X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

/-- **The check**: the entry reaches 50 with the prologue's frame. -/
theorem check {k : Nat} (hp : Placed code k) {m : MachineData} (he : EP m) :
    Eventually stepX (At50 k m) ⟨m, Host.addrOf k⟩ :=
  search (proOk hp) (oOk hp) (jOk hp) (iOk hp) he

end

end X86.Pilot.ExecScalarsSetup
