module

public import X86.Pilot.Program
public import X86.Pilot.SweepNProgram
public import X86.Pilot.SpecExtendLvProgram
public import X86.Pilot.SdSpec

/-!
# Sweep SD in the program

`statement::statement_digest` (`Statement_statement_digest`) by `Sd.spec`: `hash_to_scalars`, `hash_from_state`,
`da::digest`, `DeferredBytecodeClaim::cells` and `Vec<u8>`'s `spec_extend` (`specExtendLv`) discharged, libc's
allocator succeeding, no live block ending at the top of the address space (`Sd.TopOk`).
-/

namespace X86.Pilot

@[expose] public section

/-- `aggregation::statement::statement_digest`: its contract at its address in the program, its callees' contracts
discharged, libc's allocator succeeding, no live block ending at the top of the address space. -/
theorem statementDigest [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (htop : Sd.TopOk) :
    Spec (Host.addrOf X86.Code.F.Statement_statement_digest_33f03de4.offset) Sd.Pre Sd.Post :=
  Sd.spec (X86.Code.F.Statement_statement_digest_33f03de4.placed h) hlibc htop
    (Spec.at_entry (X86.Code.F.Merkle_hash_to_scalars_729d8cd6.placed h) X86.Code.F.Merkle_hash_to_scalars_729d8cd6.entry_at
      (hashToScalars h))
    (Spec.at_entry (X86.Code.F.Keccak256_hash_from_state_5df1209d.placed h) X86.Code.F.Keccak256_hash_from_state_5df1209d.entry_at
      (hashFromState h))
    (Spec.at_entry (X86.Code.F.Da_digest_f98daad0.placed h) X86.Code.F.Da_digest_f98daad0.entry_at (daDigest h))
    (Spec.at_entry (X86.Code.F.Cells_19d5c705.placed h) X86.Code.F.Cells_19d5c705.entry_at (deferredCells h hlibc))
    (Spec.at_entry (X86.Code.F.Spec_extend_0f894c1a.placed h) X86.Code.F.Spec_extend_0f894c1a.entry_at (specExtendLv h hlibc))

end

end X86.Pilot
