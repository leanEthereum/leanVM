module

public import X86.Pilot.Program
public import X86.Pilot.TWPSpec
public import X86.Code.F.Table_write_pairs
public import X86.Code.Placed

/-!
# Sweep TWP in the program

`keccak_gkr::table::write_pairs` (`Table_write_pairs`) by `TWP.spec`: libc's allocator (`malloc` succeeding, `free`)
discharged, given `dispatch`'s contract and `New_call_6`'s over the per-index semantics `X` (`TWP.TaskSpec`).
-/

namespace X86.Pilot

@[expose] public section

/-- `stable_keccak_gkr::table::write_pairs(summand, source, out, eq)`: its contract at its address in the program,
libc's allocator succeeding, given `dispatch`'s contract and the task's. -/
theorem tableWritePairs [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {X : TWP.Ix} (hd : DispatchKit.DispatchSpec D) (hT : TWP.TaskSpec D X) :
    Spec (Host.addrOf X86.Code.F.Table_write_pairs.offset) (TWP.Pre D X) (TWP.Post D X) :=
  TWP.spec (X86.Code.F.Table_write_pairs.placed h) hlibc.mallocOk hlibc.free hd hT

end

end X86.Pilot
