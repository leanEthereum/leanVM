module

public import X86.Pilot.Program
public import X86.Pilot.SweepDProgram
public import X86.Pilot.FromElemF128
public import X86.Pilot.FromElemF64
public import X86.Pilot.FromIter2
public import X86.Code.F.From_elem_2
public import X86.Code.F.From_elem_3
public import X86.Code.F.From_iter_2

/-!
# Sweep G in the program

`vec![F128::ZERO; n]` (`From_elem_2`) by `FromElemF128.spec` and `vec![F64::ZERO; n]` (`From_elem_3`) by
`FromElemF64.spec`: `__rust_alloc` and `spec_extend_with` discharged, libc's allocator succeeding.
`Vec<(LeanXmssPublicKey, [u8; 32])>::from_iter` (`From_iter_2`) by `FromIter2.spec`.
-/

namespace X86.Pilot

@[expose] public section

/-- `<F128 as SpecFromElem>::from_elem` (`stable_pcs`, the zero element): its contract at its address in the program,
libc's allocator succeeding. -/
theorem fromElemF128 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.From_elem_2.offset) FromElemF128.Pre FromElemF128.Post :=
  FromElemF128.spec (X86.Code.F.From_elem_2.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (rustAllocNN h hmal hpm))
    (Spec.at_entry (X86.Code.F.Spec_extend_with.placed h) X86.Code.F.Spec_extend_with.entry_at
      (specExtendWith h hmal hpm hrl hfree))

/-- `<F64 as SpecFromElem>::from_elem` (`stable_pcs`, the zero element): its contract at its address in the program,
libc's allocator succeeding. -/
theorem fromElemF64 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.From_elem_3.offset) FromElemF64.Pre FromElemF64.Post :=
  FromElemF64.spec (X86.Code.F.From_elem_3.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (rustAllocNN h hmal hpm))
    (Spec.at_entry (X86.Code.F.Spec_extend_with_2.placed h) X86.Code.F.Spec_extend_with_2.entry_at
      (specExtendWith2 h hmal hpm hrl hfree))

/-- `Vec<(LeanXmssPublicKey, [u8; 32])>::from_iter` over 64-byte pairs (`aggregation::node`): its contract at its
address in the program, given a `malloc` and a `posix_memalign` that succeed. -/
theorem fromIter2 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk) :
    Spec (Host.addrOf X86.Code.F.From_iter_2.offset) FromIter2.Pre FromIter2.Post :=
  FromIter2.spec (X86.Code.F.From_iter_2.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (rustAllocNN h hmal hpm))

end

end X86.Pilot
