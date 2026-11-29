module

public import X86.Pilot.SpecExtendProgram
public import X86.Pilot.ToBytes2
public import X86.Code.F.To_bytes_2

/-!
# Sweep J in the program

`AggregateClaims::to_bytes` (`To_bytes_2`) by `ToBytes2.spec`: `spec_extend` (`specExtend`) and `grow_one`
(`GrowNN.growOne_4`) discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `claims::AggregateClaims::to_bytes`: its contract at its address in the program, libc's allocator succeeding. -/
theorem toBytes2 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.To_bytes_2.offset) ToBytes2.Pre ToBytes2.Post :=
  ToBytes2.spec (X86.Code.F.To_bytes_2.placed h)
    (Spec.at_entry (X86.Code.F.Spec_extend.placed h) X86.Code.F.Spec_extend.entry_at (specExtend h hmal hpm hrl hfree))
    (Spec.at_entry (X86.Code.F.Grow_one_4.placed h) X86.Code.F.Grow_one_4.entry_at (GrowNN.growOne_4 h hmal hrl))

end

end X86.Pilot
