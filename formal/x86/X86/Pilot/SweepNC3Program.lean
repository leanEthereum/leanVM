module

public import X86.Pilot.Program
public import X86.Pilot.NC3Spec
public import X86.Code.F.New_call_b312df2e

/-!
# `product::polynomial`'s pool task in the program

`New_call_3` by `NC3Spec.spec`: `memset` and `stable_parallel::block` discharged, libc's allocator taken from
`Alloc.Libc`; the fold's body (`NC3Model.BodyOk`, with `BP` its precondition) remains.
-/

namespace X86.Pilot

@[expose] public section

end

end X86.Pilot
