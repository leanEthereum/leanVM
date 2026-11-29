module

public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.Tensor
public import X86.Code.F.Whir_induce_tensor

/-!
# Sweep L in the program

`whir_induce::tensor` (`Whir_induce_tensor`) by `Tensor.spec`: `grow_amortized` (`verifier`'s copy) and `memcpy`
discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `whir_induce::tensor` (`stable_pcs`): its contract at its address in the program, libc's allocator succeeding. -/
theorem whirInduceTensor [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Whir_induce_tensor.offset) Tensor.Pre Tensor.Post :=
  Tensor.spec (X86.Code.F.Whir_induce_tensor.placed h) hmal
    (Spec.at_entry (X86.Code.F.Grow_amortized_3.placed h) X86.Code.F.Grow_amortized_3.entry_at
      (GrowNN.growAmortized3 h hmal hpm hrl hfree))
    (memcpy h)

end

end X86.Pilot
