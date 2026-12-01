module

public import X86.Pilot.Program
public import X86.Pilot.MsoBody

/-!
# Sweep H in the program

`verifier::multilinear::stack_offsets` at its address, libc's allocators assumed to succeed.
-/

namespace X86.Pilot

@[expose] public section

/-- `verifier::multilinear::stack_offsets`: its contract at its address in the program, given allocators that succeed,
`vec![0u64; n]`'s contract discharged. -/
theorem multilinearStackOffsets [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Multilinear_stack_offsets_1bbfae70.offset) Mso.Pre Mso.Post :=
  Mso.spec (X86.Code.F.Multilinear_stack_offsets_1bbfae70.placed h)
    (Spec.at_entry (X86.Code.F.Vec_from_elem_global_cd222801.placed h) X86.Code.F.Vec_from_elem_global_cd222801.entry_at
      (fromElemU64 h hlibc))

end

end X86.Pilot
