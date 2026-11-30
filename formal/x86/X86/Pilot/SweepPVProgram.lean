module

public import X86.Pilot.Program
public import X86.Pilot.SweepOProgram
public import X86.Pilot.PairValuesTask
public import X86.Pilot.PairValuesPad
public import X86.Pilot.PairValuesShort
public import X86.Pilot.PairValuesRound
public import X86.Pilot.PairValuesHead
public import X86.Pilot.PairValuesChunkStep
public import X86.Pilot.PairValuesHalf2
public import X86.Pilot.PairValuesTab
public import X86.Pilot.PairValuesRed
public import X86.Pilot.PairValuesTail
public import X86.Code.F.Table_pair_values
public import X86.Code.Placed

/-!
# `keccak_gkr::table::pair_values` in the program

`Table_pair_values` by `PairValuesTask.spec` from its steps: `memset`, `memcpy`, `Layer::state`, `transpose_bytes`,
`map_sums`, `F128x8::mul_unreduced`, `Acc8::reduce` and `Summand::pair` discharged by their contracts in the program.
-/

namespace X86.Pilot

@[expose] public section

/-- `stable_keccak_gkr::table::pair_values`: its contract at its address in the program, its callees' discharged. -/
theorem pairValues [XHost] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Table_pair_values.offset) PairValuesModel.Pre PairValuesModel.Post :=
  have hp := X86.Code.F.Table_pair_values.placed h
  have hms := Spec.at_entry (X86.Code.F.Kernels_map_sums.placed h) X86.Code.F.Kernels_map_sums.entry_at (mapSums h)
  have hpr := Spec.at_entry (X86.Code.F.Pair.placed h) X86.Code.F.Pair.entry_at (summandPair h)
  have htb := transposeBytesL h
  PairValuesTask.spec ⟨PairValuesPad.s0 hp (memset h) (memcpy h)
      (Spec.at_entry (X86.Code.F.State.placed h) X86.Code.F.State.entry_at (layerState h)),
    PairValuesShort.s155 hp, PairValuesShort.s258 hp, PairValuesRound.s60 hp, PairValuesHead.s67 hp htb,
    PairValuesChunkStep.s93 hp htb hms, PairValuesHalf2.s135 hp hms hpr,
    PairValuesTab.s176 hp
      (Spec.at_entry (X86.Code.F.Mul_unreduced.placed h) X86.Code.F.Mul_unreduced.entry_at (mulUnreduced h)),
    PairValuesRed.s200 hp (Spec.at_entry (X86.Code.F.Reduce.placed h) X86.Code.F.Reduce.entry_at (accReduce h)),
    PairValuesTurn.s203 hp hpr, PairValuesTail.s261 hp⟩

end

end X86.Pilot
