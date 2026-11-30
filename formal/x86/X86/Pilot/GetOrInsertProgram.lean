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

theorem getOrInsert [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Get_or_insert.offset) GetOrInsert.Pre GetOrInsert.Post :=
  GetOrInsert.spec (X86.Code.F.Get_or_insert.placed h)
    (Spec.at_entry (X86.Code.F.Slot.placed h) X86.Code.F.Slot.entry_at (WordMapSlot.spec (X86.Code.F.Slot.placed h)))
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc.placed h) hlibc.mallocOk hlibc.posixMemalignOk))
    hlibc.free

end

end X86.Pilot.GetOrInsertProgram
