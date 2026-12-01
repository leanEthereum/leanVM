module

public import X86.Pilot.SweepNProgram
public import X86.Pilot.AddScalarsTurn
public import X86.Pilot.GrindZero
public import X86.Pilot.RoundPolySpec

/-!
# Sweep Y in the program

The prover's sumcheck chain: `ProverState::add_scalars` (libc's allocators assumed to succeed), `grind_from` and
`grind` at zero bits (no hypotheses), `add_round_poly` (libc's allocators assumed to succeed).
-/

namespace X86.Pilot

@[expose] public section

/-- `fiat_shamir_prover::transcript::ProverState::add_scalars`: its contract at its address in the program,
`add_scalar`'s discharged, libc's allocator succeeding. -/
theorem proverAddScalars [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Add_scalars_7c6020c4.offset) AddScalars.Pre AddScalars.Post :=
  AddScalars.spec (X86.Code.F.Add_scalars_7c6020c4.placed h)
    (Spec.at_entry (X86.Code.F.Add_scalar_364b598d.placed h) X86.Code.F.Add_scalar_364b598d.entry_at
      (proverAddScalar h hlibc))

/-- `ProverState::grind_from` at zero bits: its contract at its address in the program, no hypotheses. -/
theorem proverGrindFrom0 [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Grind_from_2ec41040.offset) GrindFrom0.Pre GrindFrom0.Post :=
  Sym.Spec.of_tail_placed (s := X86.Code.F.Grind_from_2ec41040.sym) (l := X86.Code.F.Grind_from_836b3d50.sym) rfl
    (X86.Code.F.Grind_from_2ec41040.placed h) (X86.Code.F.Grind_from_836b3d50.placed h)
    X86.Code.F.Grind_from_836b3d50.entry_at (GrindFrom0.spec (X86.Code.F.Grind_from_836b3d50.placed h))

/-- `ProverState::grind` at zero bits: its contract at its address in the program, no hypotheses. -/
theorem proverGrind0 [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Grind_ce796b59.offset) GrindZero.Pre GrindZero.Post :=
  GrindZero.spec (X86.Code.F.Grind_ce796b59.placed h)
    (Spec.at_entry (X86.Code.F.Grind_from_2ec41040.placed h) X86.Code.F.Grind_from_2ec41040.entry_at (proverGrindFrom0 h))

/-- `ProverState::add_round_poly`: its contract at its address in the program, `add_scalar`'s and `grind`'s (at zero
bits) discharged, libc's allocator succeeding. -/
theorem proverAddRoundPoly [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Add_round_poly_7884dce4.offset) RoundPoly.Pre RoundPoly.Post :=
  RoundPoly.spec (X86.Code.F.Add_round_poly_7884dce4.placed h)
    (Spec.at_entry (X86.Code.F.Add_scalar_364b598d.placed h) X86.Code.F.Add_scalar_364b598d.entry_at
      (proverAddScalar h hlibc))
    (Spec.at_entry (X86.Code.F.Grind_ce796b59.placed h) X86.Code.F.Grind_ce796b59.entry_at (proverGrind0 h))

end

end X86.Pilot
