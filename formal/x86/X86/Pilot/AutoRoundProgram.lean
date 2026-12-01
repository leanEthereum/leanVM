module

public import X86.Auto.RoundGrow3
public import X86.Pilot.AutoARPProgram
public import X86.Pilot.AutoF128InvProgram
public import X86.Pilot.AutoPolyEvalProgram
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.FieldMul
public import X86.Code.Placed

/-!
# `Sumcheck::round` in the program (X86/Auto)

`Round_2cec2052`, its contract as views (`Auto.Rnd.PreV`/`PostV`, the two vectors' move a `Mov`): `inv`, `mul`,
`add_round_poly`, `sample`, `poly_eval` at their labels by their program theorems, `grow_one` by `growOne_vec` over
its copy's (libc's allocator succeeding).
-/

namespace X86.Pilot

@[expose] public section

/-- **`Sumcheck::round`**, its contract as views. -/
theorem roundV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Round_2cec2052.offset) Auto.Rnd.PreV Auto.Rnd.PostV :=
  Auto.Rnd.spec (X86.Code.F.Round_2cec2052.placed h)
    (Spec.at_entry (X86.Code.F.Inv_26c87f07.placed h) X86.Code.F.Inv_26c87f07.entry_at (f128InvAuto h))
    (Spec.at_entry (X86.Code.F.Field_mul_34eb0621.placed h) X86.Code.F.Field_mul_34eb0621.entry_at
      (FieldMul.spec (X86.Code.F.Field_mul_34eb0621.placed h) (X86.Code.F.X86_mul_b93ad682.placed h)))
    (Spec.at_entry (X86.Code.F.Add_round_poly_7884dce4.placed h) X86.Code.F.Add_round_poly_7884dce4.entry_at
      (addRoundPolyV h hlibc))
    (fun t xs => Spec.at_entry (X86.Code.F.Sample_373eccbb.placed h) X86.Code.F.Sample_373eccbb.entry_at
      (sampleV h t xs))
    (Spec.at_entry (X86.Code.F.Multilinear_poly_eval_b6010970.placed h)
      X86.Code.F.Multilinear_poly_eval_b6010970.entry_at (polyEvalAuto h))
    (fun _ _ _ => Spec.at_entry (X86.Code.F.Grow_one_24935e26.placed h) X86.Code.F.Grow_one_24935e26.entry_at
      (RustStd.growOne_vec (GrowNN.growOne_12 h hlibc) (by decide) rfl (by decide)))

end

end X86.Pilot
