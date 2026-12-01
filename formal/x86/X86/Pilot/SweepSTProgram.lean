module

public import X86.Pilot.Program
public import X86.Pilot.STStreamSpec
public import X86.Pilot.STPushSpec
public import X86.Code.F.Push_e369d0fd
public import X86.Code.F.Grow_one_62a63721
public import X86.Pilot.GrowNNProgram
public import X86.Code.F.Stream_8ace1ff9

/-!
# Sweep ST in the program

`Hints::stream` (`Stream`) by `STStream.spec`, `__rust_alloc`'s, `memcpy`'s and `grow_one`'s contracts discharged,
libc's allocator succeeding; `Hints::push` (`Push`) by `STPush.spec`, `Hints::stream`'s and `grow_one`'s discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- `Hints::stream`: its contract at its address in the program, libc's allocator succeeding. -/
theorem hintsStream [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Stream_8ace1ff9.offset) STStream.Pre STStream.Post :=
  STStream.spec (X86.Code.F.Stream_8ace1ff9.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk))
    (memcpy h)
    (Spec.at_entry (X86.Code.F.Grow_one_8ca521be.placed h) X86.Code.F.Grow_one_8ca521be.entry_at (GrowNN.growOne_2 h hlibc))

/-- `Hints::push`: its contract at its address in the program, libc's allocator succeeding. -/
theorem hintsPush [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Push_e369d0fd.offset) STPush.Pre STPush.PostF :=
  STPush.spec (X86.Code.F.Push_e369d0fd.placed h)
    (Spec.at_entry (X86.Code.F.Stream_8ace1ff9.placed h) X86.Code.F.Stream_8ace1ff9.entry_at (hintsStream h hlibc))
    (Spec.at_entry (X86.Code.F.Grow_one_62a63721.placed h) X86.Code.F.Grow_one_62a63721.entry_at (GrowNN.growOne h hlibc))

end

end X86.Pilot
