module

public import X86.Pilot.Program
public import X86.Pilot.ColKappaSpec

/-!
# `cpu::layout::col_kappa_sources` in the program

Its contract at its address, libc's `malloc` assumed to succeed.
-/

namespace X86.Pilot

@[expose] public section

/-- `cpu::layout::col_kappa_sources`: its contract at its address in the program, given a `malloc` that succeeds. -/
theorem layoutColKappaSources [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost)) :
    Spec (Host.addrOf X86.Code.F.Layout_col_kappa_sources.offset) ColKappa.Pre ColKappa.Post :=
  ColKappa.spec (X86.Code.F.Layout_col_kappa_sources.placed h) hmal

end

end X86.Pilot
