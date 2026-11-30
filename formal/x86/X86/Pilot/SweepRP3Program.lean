module

public import X86.Pilot.SweepRPProgram
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.RoundSpec
public import X86.Code.Placed

/-!
# Sweep RP3 in the program

The keccak GKR's sumcheck round, `Sumcheck::round` (`stable_keccak_gkr::layer`), by `Round.spec`: `field::mul`'s,
`add_round_poly`'s (at zero bits), `sample`'s and `RawVec::grow_one`'s contracts discharged by their program theorems,
libc's allocator succeeding. `F128::inv`'s and `poly_eval`'s contracts are hypotheses (`hF128Inv`, `hPolyEvalS`):
their proofs stated the contracts of the code before the switch to the verification-stabilized binary, which the
new code need not meet (`poly_eval` now pushes registers and calls `lanes::x86::mul`, while `PolyEval.Pre` maps only
the return address and `PolyEvalFrame.PostS` keeps all data memory: audit 7, H3).
-/

namespace X86.Pilot

@[expose] public section

/-- `stable_keccak_gkr::layer::Sumcheck::round`: its contract at its address in the program, `field::mul`'s,
`add_round_poly`'s, `sample`'s and `grow_one`'s (alignment 8, size 16) discharged, libc's allocator succeeding,
given `F128::inv`'s and `poly_eval`'s old contracts (`hF128Inv`, `hPolyEvalS`; the latter false of the new code). -/
theorem proverRound [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hF128Inv : Spec (Host.addrOf X86.Code.F.Inv_26c87f07.offset) F128Inv.Pre F128Inv.Post) (hPolyEvalS : Spec (Host.addrOf X86.Code.F.Multilinear_poly_eval_b6010970.offset) PolyEval.Pre PolyEvalFrame.PostS) :
    Spec (Host.addrOf X86.Code.F.Round_2cec2052.offset) Round.Pre Round.Post :=
  Round.spec (X86.Code.F.Round_2cec2052.placed h)
    (Spec.at_entry (X86.Code.F.Inv_26c87f07.placed h) X86.Code.F.Inv_26c87f07.entry_at (hF128Inv))
    (Spec.at_entry (X86.Code.F.Field_mul_34eb0621.placed h) X86.Code.F.Field_mul_34eb0621.entry_at (fieldMul h))
    (Spec.at_entry (X86.Code.F.Add_round_poly_7884dce4.placed h) X86.Code.F.Add_round_poly_7884dce4.entry_at
      (proverAddRoundPoly h hlibc))
    (Spec.at_entry (X86.Code.F.Sample_373eccbb.placed h) X86.Code.F.Sample_373eccbb.entry_at (sample h))
    (Spec.at_entry (X86.Code.F.Multilinear_poly_eval_b6010970.placed h) X86.Code.F.Multilinear_poly_eval_b6010970.entry_at
      (hPolyEvalS))
    (Spec.at_entry (X86.Code.F.Grow_one_24935e26.placed h) X86.Code.F.Grow_one_24935e26.entry_at (GrowNN.growOne_12 h hlibc))

end

end X86.Pilot
