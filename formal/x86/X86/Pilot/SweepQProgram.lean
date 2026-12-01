module

public import X86.Code.Placed
public import X86.Pilot.NC32

/-!
# Sweep Q in the program

`Folded::transpose`'s pool task (`New_call_32`) by `NC32.spec`, hypothesis-free.
-/

namespace X86.Pilot

@[expose] public section

/-- The pool task of `Folded::transpose` (`stable_pcs::whir_lanes`): its contract at its address in the program. -/
theorem newCall32 [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_fc11af1c.offset) NC32.Pre NC32.Post :=
  NC32.spec (X86.Code.F.New_call_fc11af1c.placed h)

end

end X86.Pilot
