module

public import X86.Pilot.SweepLO2Program
public import X86.Pilot.LayoutOfFinOk
public import X86.Pilot.SweepHProgram
public import X86.Code.F.Grow_one_23
public import X86.Code.F.Multilinear_stack_offsets

/-!
# Sweep LO3 in the program

`cpu::layout::layout_of` at its address in the program, `col_kappas` and everything from block 56 (`kappaOk'`,
`finOk'`) discharged by `col_kappa_sources`', `grow_one`'s, `stack_offsets`', `__rust_alloc`'s and libc's
`free`'s contracts; the entry and the tables' turn (`EntryOk`, `TurnOk`) still hypotheses.
-/

namespace X86.Pilot

@[expose] public section

/-- `cpu::layout::layout_of`: its contract at its address in the program, given the entry and the tables' turn
there. -/
theorem layoutOfOfParts3 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (he : LayoutOf.EntryOk X86.Code.F.Layout_layout_of.offset)
    (ht : LayoutOf.TurnOk X86.Code.F.Layout_layout_of.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_layout_of.offset) LayoutOf.Pre LayoutOf.Post :=
  layoutOfOfParts2 h hlibc he ht (LayoutOf.finOk' (X86.Code.F.Layout_layout_of.placed h)
    (Spec.at_entry (X86.Code.F.Grow_one_23.placed h) X86.Code.F.Grow_one_23.entry_at (GrowNN.growOne_24 h hlibc))
    (Spec.at_entry (X86.Code.F.Multilinear_stack_offsets.placed h) X86.Code.F.Multilinear_stack_offsets.entry_at
      (multilinearStackOffsets h hlibc))
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (GrowNN.rustAlloc h hlibc))
    hlibc.free)

end

end X86.Pilot
