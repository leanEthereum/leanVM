module

public import X86.Pilot.Program
public import X86.Pilot.SweepPVProgram
public import X86.Pilot.NC6Spec
public import X86.Code.F.New_call_2f8a699f
public import X86.Code.Placed

/-!
# `write_pairs`' pool task in the program

`New_call_6` (`fold_reduce`'s block task in `table::write_pairs`) by `NC6Model.spec`: `stable_parallel::block`
discharged by its program theorem. `table::pair_values` is the hypothesis `hPairValues`: its pre-switch contract
(frame 4112 and eight callees, now 184 and two), not verified for the new code. The caller gives `P`, pair `i`'s
values and rows, through `NC6Model.Pre`'s `pv` (`pair_values`' precondition and result in any memory that differs from
the task's entry only in what the task writes).
-/

namespace X86.Pilot

@[expose] public section

/-- **The pool task of `keccak_gkr::table::write_pairs`** (`New_call_6`): its contract at its address in the program,
`block`'s contract discharged, `pair_values`' a hypothesis (pre-switch, unverified for the new code). -/
theorem writePairsTask [XHostV] (h : Host.prog = X86.Code.prog) (P : NC6Model.PV)
    (hPairValues : Spec (Host.addrOf X86.Code.F.Table_pair_values_4db91217.offset) PairValuesModel.Pre PairValuesModel.Post) :
    Spec (Host.addrOf X86.Code.F.New_call_2f8a699f.offset) (NC6Model.Pre P) (NC6Model.Post P) :=
  NC6Model.spec (X86.Code.F.New_call_2f8a699f.placed h)
    (Spec.at_entry (X86.Code.F.Stable_parallel_block_433b8b13.placed h) X86.Code.F.Stable_parallel_block_433b8b13.entry_at (block h))
    (Spec.at_entry (X86.Code.F.Table_pair_values_4db91217.placed h) X86.Code.F.Table_pair_values_4db91217.entry_at (hPairValues))

end

end X86.Pilot
