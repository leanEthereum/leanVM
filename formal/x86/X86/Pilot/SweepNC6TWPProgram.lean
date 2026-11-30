module

public import X86.Pilot.SweepTWPProgram
public import X86.Pilot.SweepNC6Program
public import X86.Pilot.NC6TWP

/-!
# `write_pairs` with its task's contract discharged

`tableWritePairs` takes `New_call_6`'s contract as `TWP.TaskSpec D X`; `NC6TWP.taskSpec` gives it from
`writePairsTask`, given `NC6TWP.Adapt D X` (the per-index semantics `X` is `pair_values`' at each call the task makes).
-/

namespace X86.Pilot

@[expose] public section

/-- **`stable_keccak_gkr::table::write_pairs`**: its contract at its address in the program, libc's allocator
succeeding, `New_call_6`'s contract discharged, given `dispatch`'s contract and `X` matching `pair_values`
(`NC6TWP.Adapt`). -/
theorem tableWritePairs' [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {X : TWP.Ix} (hd : DispatchKit.DispatchSpec D) (hX : NC6TWP.Adapt D X) :
    Spec (Host.addrOf X86.Code.F.Table_write_pairs.offset) (TWP.Pre D X) (TWP.Post D X) :=
  tableWritePairs h hlibc hd (NC6TWP.taskSpec hX fun P =>
    Spec.at_entry (X86.Code.F.New_call_6.placed h) X86.Code.F.New_call_6.entry_at (writePairsTask h P))

end

end X86.Pilot
