module

public import X86.Code.Placed
public import X86.Pilot.GetOrInsert
public import X86.Pilot.RustAllocNN

/-!
# `cpu::hints::WordMap::get_or_insert` in the program

Its contract at its address, `slot`'s and `__rust_alloc`'s discharged; libc's `malloc`, `posix_memalign` (succeeding)
and `free` assumed, as in `Program.lean`.
-/

namespace X86.Pilot.GetOrInsertProgram

open X86.Pilot

@[expose] public section

theorem getOrInsert [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Get_or_insert.offset) GetOrInsert.Pre GetOrInsert.Post :=
  GetOrInsert.spec (X86.Code.F.Get_or_insert.placed h)
    (Spec.at_entry (X86.Code.F.Slot.placed h) X86.Code.F.Slot.entry_at (WordMapSlot.spec (X86.Code.F.Slot.placed h)))
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc.placed h) hmal hpm))
    hfree

end

end X86.Pilot.GetOrInsertProgram
