module

public import X86.Pilot.SweepRPProgram
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.RoundSpec
public import X86.Pilot.AutoPolyEvalProgram
public import X86.Pilot.AutoF128InvProgram
public import X86.Code.Placed

/-!
# Sweep RP3 in the program

The keccak GKR's sumcheck round, `Sumcheck::round` (`stable_keccak_gkr::layer`), by `Round.spec`: `F128::inv`'s,
`field::mul`'s, `add_round_poly`'s (at zero bits), `sample`'s, `poly_eval`'s and `RawVec::grow_one`'s contracts
discharged by their program theorems (`F128::inv` and `poly_eval` by `f128InvAuto` and `polyEvalAuto`, the
verification-stabilized code calling `lanes::x86::mul`), libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `stable_keccak_gkr::layer::Sumcheck::round`: its contract at its address in the program, `F128::inv`'s,
`field::mul`'s, `add_round_poly`'s (at zero bits), `sample`'s, `poly_eval`'s and `grow_one`'s (alignment 8, size 16)
discharged, libc's allocator succeeding. -/
theorem proverRound [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Round_2cec2052.offset) Round.Pre Round.Post :=
  Round.spec (X86.Code.F.Round_2cec2052.placed h)
    (Spec.at_entry (X86.Code.F.Inv_26c87f07.placed h) X86.Code.F.Inv_26c87f07.entry_at (f128InvAuto h))
    (Spec.at_entry (X86.Code.F.Field_mul_34eb0621.placed h) X86.Code.F.Field_mul_34eb0621.entry_at (fieldMul h))
    (Spec.at_entry (X86.Code.F.Add_round_poly_7884dce4.placed h) X86.Code.F.Add_round_poly_7884dce4.entry_at
      (proverAddRoundPoly h hlibc))
    (Spec.at_entry (X86.Code.F.Sample_373eccbb.placed h) X86.Code.F.Sample_373eccbb.entry_at (sample h))
    (Spec.at_entry (X86.Code.F.Multilinear_poly_eval_b6010970.placed h)
      X86.Code.F.Multilinear_poly_eval_b6010970.entry_at (polyEvalAuto h))
    (Spec.at_entry (X86.Code.F.Grow_one_24935e26.placed h) X86.Code.F.Grow_one_24935e26.entry_at
      (GrowNN.growOne_12 h hlibc))

end

end X86.Pilot
