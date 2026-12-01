module

public import X86.Pilot.DropLoopProgram
public import X86.Pilot.DropNicheCopies

/-!
# More drop glues in the program

`DropNiche`'s contract at `ptr::drop_glue::<Option<SplitEq>>`'s address in the program, libc's `free` assumed.
-/

namespace X86.Pilot

@[expose] public section

/-- The drop glue of `Option<SplitEq>`: `None` (`lo`'s capacity at `-1`) frees nothing, else `lo`'s and `hi`'s
buffers freed: its contract at its address in the program, libc's `free` assumed. -/
theorem dropNiche_splitEq [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_480a90c8.offset) (DropNiche.Pre DropNiche.splitEq)
      (DropNiche.Post DropNiche.splitEq) :=
  DropNiche.spec (X86.Code.F.Ptr_drop_glue_480a90c8.placed h) DropNiche.splitEq_ok hlibc.free

end

end X86.Pilot
