module

public import X86.Code.Placed
public import X86.Pilot.MlFold

/-!
# Sweep LMC in the program

`multilinear::fold` (`Multilinear_fold`) by `MlFold.spec`, libc's `malloc` assumed to succeed.
-/

namespace X86.Pilot

@[expose] public section

/-- `stable_primitives::multilinear::fold`: its contract at its address in the program, given a `malloc` that
succeeds. -/
theorem multilinearFold [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Multilinear_fold.offset) MlFold.Pre MlFold.Post :=
  MlFold.spec (X86.Code.F.Multilinear_fold.placed h) hlibc.mallocOk

end

end X86.Pilot
