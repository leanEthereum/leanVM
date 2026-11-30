module

public import X86.Pilot.Program
public import X86.Pilot.NC18
public import X86.Code.F.New_call_18

/-!
# Sweep R in the program

`build_leaves`' pool task (`New_call_18`) by `NC18.spec`: `Formula::leaves` (`leaves`) discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- `build_leaves`' pool task (`stable_lean_vm_core::leaf`): its contract at its address in the program. -/
theorem buildLeavesTask [XHost] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_18.offset) NC18Model.Pre NC18Model.Post :=
  NC18.spec (X86.Code.F.New_call_18.placed h)
    (Spec.at_entry (X86.Code.F.Leaves.placed h) X86.Code.F.Leaves.entry_at (leaves h))

end

end X86.Pilot
