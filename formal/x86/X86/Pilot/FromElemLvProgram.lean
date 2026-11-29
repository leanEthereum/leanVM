module

public import X86.Pilot.SweepGProgram
public import X86.Pilot.FromElemLv
public import X86.Pilot.NC35Body
public import X86.Pilot.NC35BodyWalks

/-!
# `from_elem` with the registry kept, in the program

`vec![F128::ZERO; n]` (`From_elem_2`) by `FromElemF128.specLv`, its `spec_extend_with` (`Spec_extend_with`) by
`SpecExtendWith.specLv`: the contract `NC35Body.FeLv` that `New_call_35`'s body takes, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `<Vec<F128> as SpecExtendWith<F128>>::spec_extend_with`: `specExtendWith` with every entry of the registry kept
for `n = 0`. -/
theorem specExtendWithLv [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Spec_extend_with.offset) SpecExtendWith.Pre SpecExtendWith.PostLv :=
  SpecExtendWith.specLv (X86.Code.F.Spec_extend_with.placed h)
    (Spec.at_entry (X86.Code.F.Grow_amortized_3.placed h) X86.Code.F.Grow_amortized_3.entry_at
      (GrowNN.growAmortized3 h hmal hpm hrl hfree))

/-- `<F128 as SpecFromElem>::from_elem` (`stable_pcs`, the zero element) at its label: `fromElemF128` with every entry
of the registry kept but the new buffer's, libc's allocator succeeding. -/
theorem fromElemF128Lv [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Labels.label NC35BodyWalks.feL) FromElemF128.Pre NC35Body.FeLv :=
  Spec.at_entry (X86.Code.F.From_elem_2.placed h) X86.Code.F.From_elem_2.entry_at
    (FromElemF128.specLv (X86.Code.F.From_elem_2.placed h)
      (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
        (rustAllocNN h hmal hpm))
      (Spec.at_entry (X86.Code.F.Spec_extend_with.placed h) X86.Code.F.Spec_extend_with.entry_at
        (specExtendWithLv h hmal hpm hrl hfree)))

end

end X86.Pilot
