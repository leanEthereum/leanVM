module

public import X86.Pilot.GrowNNProgram
public import X86.Pilot.SpecExtendWith2
public import X86.Pilot.SpecExtendWith
public import X86.Code.F.Spec_extend_with_2
public import X86.Code.F.Spec_extend_with

/-!
# Sweep D in the program

`Vec<F64>::spec_extend_with` (`Spec_extend_with_2`) by `SpecExtendWith2.spec` and `Vec<F128>`'s (`Spec_extend_with`)
by `SpecExtendWith.spec`, both calling `Grow_amortized_3`, the growth path's contract from allocators that succeed
(`GrowNN`) discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- `<Vec<F64> as SpecExtendWith<F64>>::spec_extend_with` (`stable_pcs`'s copy, zeros): its contract at its address in
the program, libc's allocator succeeding. -/
theorem specExtendWith2 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Spec_extend_with_2.offset) SpecExtendWith2.Pre SpecExtendWith2.Post :=
  SpecExtendWith2.spec (X86.Code.F.Spec_extend_with_2.placed h)
    (Spec.at_entry (X86.Code.F.Grow_amortized_3.placed h) X86.Code.F.Grow_amortized_3.entry_at
      (GrowNN.growAmortized3 h hmal hpm hrl hfree))

/-- `<Vec<F128> as SpecExtendWith<F128>>::spec_extend_with` (`stable_pcs`'s copy): its contract at its address in
the program, libc's allocator succeeding. -/
theorem specExtendWith [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Spec_extend_with.offset) SpecExtendWith.Pre SpecExtendWith.Post :=
  SpecExtendWith.spec (X86.Code.F.Spec_extend_with.placed h)
    (Spec.at_entry (X86.Code.F.Grow_amortized_3.placed h) X86.Code.F.Grow_amortized_3.entry_at
      (GrowNN.growAmortized3 h hmal hpm hrl hfree))

end

end X86.Pilot
