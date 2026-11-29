module

public import X86.Pilot.Program
public import X86.Pilot.New3
public import X86.Code.F.New_3

/-!
# Sweep S in the program

`BitFold::new` (`New_3`) by `New3.spec`: `memset` and `memcpy` discharged, libc's `malloc` succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `BitFold::new` (`stable_primitives`): its contract at its address in the program, libc's `malloc` succeeding. -/
theorem bitFoldNew [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost)) :
    Spec (Host.addrOf X86.Code.F.New_3.offset) New3.Pre New3.Post :=
  New3.spec (X86.Code.F.New_3.placed h) hmal (memset h) (memcpy h)

end

end X86.Pilot
