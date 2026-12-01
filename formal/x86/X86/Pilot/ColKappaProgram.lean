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
theorem layoutColKappaSources [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Layout_col_kappa_sources_b1db2fba.offset) ColKappa.Pre ColKappa.Post :=
  ColKappa.spec (X86.Code.F.Layout_col_kappa_sources_b1db2fba.placed h) hlibc.mallocOk

end

end X86.Pilot
