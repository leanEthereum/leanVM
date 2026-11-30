module

public import X86.Pilot.LayoutOfKappaEnd
public import X86.Pilot.ColKappaProgram
public import X86.Pilot.GrowNNProgram
public import X86.Code.F.Layout_layout_of
public import X86.Code.F.Layout_col_kappa_sources
public import X86.Code.F.Rustc_rust_alloc
public import X86.Code.Placed

/-!
# Sweep LO2 in the program

`cpu::layout::layout_of` (`Layout_layout_of`) at its address in the program, `col_kappas` (`LayoutOf.kappaOk'`)
discharged by `col_kappa_sources`', `__rust_alloc`'s and libc's `free`'s contracts; the entry, the tables' turn and
the rest from block 56 (`EntryOk`, `TurnOk`, `FinOk'`) still hypotheses.
-/

namespace X86.Pilot

@[expose] public section

/-- `cpu::layout::layout_of`: its contract at its address in the program, `col_kappas` proved, given the entry, the
tables' turn and the part from block 56 there. -/
theorem layoutOfOfParts2 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (he : LayoutOf.EntryOk X86.Code.F.Layout_layout_of.offset)
    (ht : LayoutOf.TurnOk X86.Code.F.Layout_layout_of.offset)
    (hf : LayoutOf.FinOk' X86.Code.F.Layout_layout_of.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_layout_of.offset) LayoutOf.Pre LayoutOf.Post :=
  LayoutOf.spec_of' he ht (LayoutOf.kappaOk' (X86.Code.F.Layout_layout_of.placed h)
    (Spec.at_entry (X86.Code.F.Layout_col_kappa_sources.placed h) X86.Code.F.Layout_col_kappa_sources.entry_at
      (layoutColKappaSources h hlibc))
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (GrowNN.rustAlloc h hlibc))
    hlibc.free) hf

end

end X86.Pilot
