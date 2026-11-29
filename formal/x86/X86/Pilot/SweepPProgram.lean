module

public import X86.Pilot.GetOrInsertProgram
public import X86.Pilot.SweepDProgram
public import X86.Pilot.GPowExt
public import X86.Code.F.Get_or_insert
public import X86.Code.F.Extend_2

/-!
# Sweep P in the program

`WordMap::get_or_insert` with a nonnull table (`GetOrInsert.specNz`), and `GPow::extend` (`Extend_2`) by
`GPowX.spec`: `spec_extend_with` and `get_or_insert` discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `cpu::hints::WordMap::get_or_insert`, the table nonnull after it: its contract at its address in the program,
libc's allocator succeeding. -/
theorem getOrInsertNz [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Get_or_insert.offset) GetOrInsert.Pre GetOrInsert.PostNz :=
  GetOrInsert.specNz (X86.Code.F.Get_or_insert.placed h)
    (Spec.at_entry (X86.Code.F.Slot.placed h) X86.Code.F.Slot.entry_at (WordMapSlot.spec (X86.Code.F.Slot.placed h)))
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc.placed h) hmal hpm))
    hfree

/-- `cpu::hints::GPow::extend`: its contract at its address in the program, libc's allocator succeeding. -/
theorem gpowExtend [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Extend_2.offset) GPowX.Pre GPowX.Post :=
  GPowX.spec (X86.Code.F.Extend_2.placed h)
    (Spec.at_entry (X86.Code.F.Spec_extend_with_2.placed h) X86.Code.F.Spec_extend_with_2.entry_at
      (specExtendWith2 h hmal hpm hrl hfree))
    (Spec.at_entry (X86.Code.F.Get_or_insert.placed h) X86.Code.F.Get_or_insert.entry_at
      (getOrInsertNz h hmal hpm hfree))

end

end X86.Pilot
