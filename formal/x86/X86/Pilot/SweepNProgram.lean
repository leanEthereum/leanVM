module

public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.AddScalarStore
public import X86.Pilot.CellsStore

/-!
# Sweep N in the program

Push sites through `PushKit`: `ProverState::add_scalar`, `DeferredBytecodeClaim::cells`; libc's allocators assumed
to succeed.
-/

namespace X86.Pilot

@[expose] public section

/-- `fiat_shamir_prover::transcript::ProverState::add_scalar`: its contract at its address in the program, `absorb`'s
and `grow_one`'s (16-byte elements) contracts discharged, libc's allocator succeeding. -/
theorem proverAddScalar [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Add_scalar.offset) AddScalar.Pre AddScalar.Post :=
  AddScalar.spec (X86.Code.F.Add_scalar.placed h)
    (Spec.at_entry (X86.Code.F.Absorb.placed h) X86.Code.F.Absorb.entry_at (fsAbsorb h))
    (Spec.at_entry (X86.Code.F.Grow_one_12.placed h) X86.Code.F.Grow_one_12.entry_at
      (GrowNN.growOne_12 h hlibc))

/-- `aggregation::deferred::DeferredBytecodeClaim::cells`: its contract at its address in the program, `clone`'s and
`grow_one`'s (16-byte elements) contracts discharged, libc's allocator succeeding. -/
theorem deferredCells [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Cells.offset) Cells.Pre Cells.Post :=
  Cells.spec (X86.Code.F.Cells.placed h)
    (Spec.at_entry (X86.Code.F.Clone.placed h) X86.Code.F.Clone.entry_at (vecClone h hlibc))
    (Spec.at_entry (X86.Code.F.Grow_one_12.placed h) X86.Code.F.Grow_one_12.entry_at
      (GrowNN.growOne_12 h hlibc))

end

end X86.Pilot
