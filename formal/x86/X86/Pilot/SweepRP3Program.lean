module

public import X86.Pilot.SweepRPProgram
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.RoundSpec
public import X86.Code.Placed

/-!
# Sweep RP3 in the program

The keccak GKR's sumcheck round, `Sumcheck::round` (`stable_keccak_gkr::layer`), by `Round.spec`: `F128::inv`'s,
`field::mul`'s, `add_round_poly`'s, `sample`'s, `poly_eval`'s and `RawVec::grow_one`'s contracts discharged, libc's
allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `stable_keccak_gkr::layer::Sumcheck::round`: its contract at its address in the program, `F128::inv`'s,
`field::mul`'s, `add_round_poly`'s, `sample`'s, `poly_eval`'s and `grow_one`'s (alignment 8, size 16) discharged,
libc's allocator succeeding. -/
theorem proverRound [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Round.offset) Round.Pre Round.Post :=
  Round.spec (X86.Code.F.Round.placed h)
    (Spec.at_entry (X86.Code.F.Inv_2.placed h) X86.Code.F.Inv_2.entry_at (f128Inv h))
    (Spec.at_entry (X86.Code.F.Field_mul.placed h) X86.Code.F.Field_mul.entry_at (fieldMul h))
    (Spec.at_entry (X86.Code.F.Add_round_poly.placed h) X86.Code.F.Add_round_poly.entry_at
      (proverAddRoundPoly h hlibc))
    (Spec.at_entry (X86.Code.F.Sample.placed h) X86.Code.F.Sample.entry_at (sample h))
    (Spec.at_entry (X86.Code.F.Multilinear_poly_eval.placed h) X86.Code.F.Multilinear_poly_eval.entry_at
      (polyEvalS h))
    (Spec.at_entry (X86.Code.F.Grow_one_12.placed h) X86.Code.F.Grow_one_12.entry_at (GrowNN.growOne_12 h hlibc))

end

end X86.Pilot
