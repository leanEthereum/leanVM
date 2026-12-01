module

public import X86.Pilot.GetOrInsertProgram
public import X86.Pilot.SweepDProgram
public import X86.Pilot.GPowExt
public import X86.Code.F.Get_or_insert_9a0e55ef
public import X86.Code.F.Extend_3632611c

/-!
# Sweep P in the program

`WordMap::get_or_insert` with a nonnull table (`GetOrInsert.specNz`), and `GPow::extend` (`Extend_2`) by
`GPowX.spec`: `spec_extend_with` and `get_or_insert` discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `cpu::hints::WordMap::get_or_insert`, the table nonnull after it: its contract at its address in the program,
libc's allocator succeeding. -/
theorem getOrInsertNz [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Get_or_insert_9a0e55ef.offset) GetOrInsert.Pre GetOrInsert.PostNz :=
  GetOrInsert.specNz (X86.Code.F.Get_or_insert_9a0e55ef.placed h)
    (Spec.at_entry (X86.Code.F.Slot_a08c5409.placed h) X86.Code.F.Slot_a08c5409.entry_at (WordMapSlot.spec (X86.Code.F.Slot_a08c5409.placed h)))
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk))
    hlibc.free

/-- `cpu::hints::GPow::extend`: its contract at its address in the program, libc's allocator succeeding. -/
theorem gpowExtend [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Extend_3632611c.offset) GPowX.Pre GPowX.Post :=
  GPowX.spec (X86.Code.F.Extend_3632611c.placed h)
    (Spec.at_entry (X86.Code.F.Spec_extend_with_e5b0e19e.placed h) X86.Code.F.Spec_extend_with_e5b0e19e.entry_at
      (specExtendWith2 h hlibc))
    (Spec.at_entry (X86.Code.F.Get_or_insert_9a0e55ef.placed h) X86.Code.F.Get_or_insert_9a0e55ef.entry_at
      (getOrInsertNz h hlibc))

end

end X86.Pilot
