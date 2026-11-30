module

public import X86.Pilot.Program
public import X86.Pilot.NC3Spec
public import X86.Code.F.New_call_3

/-!
# `product::polynomial`'s pool task in the program

`New_call_3` by `NC3Spec.spec`: `memset` and `stable_parallel::block` discharged, libc's allocator taken from
`Alloc.Libc`; the fold's body (`NC3Model.BodyOk`, with `BP` its precondition) remains.
-/

namespace X86.Pilot

@[expose] public section

/-- The pool task of `stable_keccak_gkr::product::polynomial` (`for_each` over `map_collect` of `fold_reduce`): its
contract at its address in the program, given the fold's body (`NC3Model.BodyOk`, with `BP` its precondition), the
callees' contracts discharged, libc's allocator succeeding. -/
theorem polynomialTask [AllocModel] [XHost] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {c : NC3Model.Cf}
    {BP : MachineData → Prop} (hbody : NC3Model.BodyOk X86.Code.F.New_call_3.offset c BP) :
    Spec (Host.addrOf X86.Code.F.New_call_3.offset) (fun m => NC3Model.Pre m ∧ BP m) (NC3Model.Post c) :=
  NC3Spec.spec (X86.Code.F.New_call_3.placed h) hbody hlibc.posixMemalignOk (memset h)
    (Spec.at_entry (X86.Code.F.Stable_parallel_block.placed h) X86.Code.F.Stable_parallel_block.entry_at (block h))

end

end X86.Pilot
