module

public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.Tensor
public import X86.Code.F.Whir_induce_tensor_7ea3d1ab

/-!
# Sweep L in the program

`whir_induce::tensor` (`Whir_induce_tensor`) by `Tensor.spec`: `grow_amortized` (`verifier`'s copy) and `memcpy`
discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `whir_induce::tensor` (`stable_pcs`): its contract at its address in the program, libc's allocator succeeding. -/
theorem whirInduceTensor [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Whir_induce_tensor_7ea3d1ab.offset) Tensor.Pre Tensor.Post :=
  Tensor.spec (X86.Code.F.Whir_induce_tensor_7ea3d1ab.placed h) hlibc.mallocOk
    (Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
      (GrowNN.growAmortized3 h hlibc))
    (memcpy h)

end

end X86.Pilot
