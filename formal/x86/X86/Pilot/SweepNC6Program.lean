module

public import X86.Pilot.Program
public import X86.Pilot.SweepPVProgram
public import X86.Pilot.NC6Spec
public import X86.Code.F.New_call_6
public import X86.Code.Placed

/-!
# `write_pairs`' pool task in the program

`New_call_6` (`fold_reduce`'s block task in `table::write_pairs`) by `NC6Model.spec`: `stable_parallel::block` and
`table::pair_values` discharged by their program theorems. The caller gives `P`, pair `i`'s values and rows, through
`NC6Model.Pre`'s `pv` (`pair_values`' precondition and result in any memory that differs from the task's entry only
in what the task writes).
-/

namespace X86.Pilot

@[expose] public section

/-- **The pool task of `keccak_gkr::table::write_pairs`** (`New_call_6`): its contract at its address in the program,
`block`'s and `pair_values`' contracts discharged. -/
theorem writePairsTask [XHost] (h : Host.prog = X86.Code.prog) (P : NC6Model.PV) :
    Spec (Host.addrOf X86.Code.F.New_call_6.offset) (NC6Model.Pre P) (NC6Model.Post P) :=
  NC6Model.spec (X86.Code.F.New_call_6.placed h)
    (Spec.at_entry (X86.Code.F.Stable_parallel_block.placed h) X86.Code.F.Stable_parallel_block.entry_at (block h))
    (Spec.at_entry (X86.Code.F.Table_pair_values.placed h) X86.Code.F.Table_pair_values.entry_at (pairValues h))

end

end X86.Pilot
