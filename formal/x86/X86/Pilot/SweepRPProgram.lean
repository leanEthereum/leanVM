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
theorem proverAddScalars [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Add_scalars.offset) AddScalars.Pre AddScalars.Post :=
  AddScalars.spec (X86.Code.F.Add_scalars.placed h)
    (Spec.at_entry (X86.Code.F.Add_scalar.placed h) X86.Code.F.Add_scalar.entry_at
      (proverAddScalar h hmal hpm hrl hfree))

/-- `ProverState::grind_from` at zero bits: its contract at its address in the program, no hypotheses. -/
theorem proverGrindFrom0 [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Grind_from.offset) GrindFrom0.Pre GrindFrom0.Post :=
  GrindFrom0.spec (X86.Code.F.Grind_from.placed h)

/-- `ProverState::grind` at zero bits: its contract at its address in the program, no hypotheses. -/
theorem proverGrind0 [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Grind.offset) GrindZero.Pre GrindZero.Post :=
  GrindZero.spec (X86.Code.F.Grind.placed h)
    (Spec.at_entry (X86.Code.F.Grind_from.placed h) X86.Code.F.Grind_from.entry_at (proverGrindFrom0 h))

/-- `ProverState::add_round_poly`: its contract at its address in the program, `add_scalar`'s and `grind`'s (at zero
bits) discharged, libc's allocator succeeding. -/
theorem proverAddRoundPoly [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Add_round_poly.offset) RoundPoly.Pre RoundPoly.Post :=
  RoundPoly.spec (X86.Code.F.Add_round_poly.placed h)
    (Spec.at_entry (X86.Code.F.Add_scalar.placed h) X86.Code.F.Add_scalar.entry_at
      (proverAddScalar h hmal hpm hrl hfree))
    (Spec.at_entry (X86.Code.F.Grind.placed h) X86.Code.F.Grind.entry_at (proverGrind0 h))

end

end X86.Pilot
