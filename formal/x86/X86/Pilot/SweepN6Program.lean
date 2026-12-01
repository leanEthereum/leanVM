module

public import X86.Pilot.Program
public import X86.Pilot.SOCS0Post
public import X86.Pilot.SOCBody
public import X86.Pilot.SOCStepKit
public import X86.Code.F.Merkle_hash_to_scalars_729d8cd6
public import X86.Pilot.SOCS48c
public import X86.Pilot.SOCS52b
public import X86.Pilot.SOCS70d
public import X86.Pilot.SOCFree
public import X86.Pilot.SOCS60d
public import X86.Pilot.EqSumsAdPre
public import X86.Pilot.SweepRPProgram
public import X86.Pilot.SweepGF2Program
public import X86.Pilot.SweepNProgram
public import X86.Pilot.WhirCommitPDTLProgram
public import X86.Pilot.AddScalarsRgT
public import X86.Pilot.EqSumsAdPost
public import X86.Code.F.Sample_vec_3beaba58
public import X86.Code.F.Multilinear_eq_sums_30834eaa
public import X86.Code.F.Add_scalar_364b598d
public import X86.Code.F.Rustc_rust_alloc_f38707ec
public import X86.Code.F.Sample_373eccbb
public import X86.Code.F.Stack_open_commit_c6308359
public import X86.Code.F.Whir_commit_words_41efdcb8
public import X86.Code.Placed

/-!
# `stack_open::commit`'s callees in the program

`sampleVecZ` (`sample_vec` with `self`'s first word zero after a sample) and `proverAddScalarsRg` (`add_scalars`
keeping the registry's invariant `Alloc.RegInv`). `Stack_open_commit`'s contract (`SOCCuts.spec_of` over its steps,
with `grind` by `proverGrindN'`, `commit_words` by `whirCommitWordsCW` and `eq_sums` by `EqSumsAd.eqSumsW`) was retired
with the switch to the verification-stabilized binary; its steps' lemmas remain (`SOCS52.pre52` now takes the
single-thread ambient state `Amb` at `grind`'s call as a hypothesis).
-/

namespace X86.Pilot

@[expose] public section

/-- `ProverState::sample_vec` with `self`'s first word zero after a sample: its contract at its address in the
program, `sample`'s and `__rust_alloc`'s (nonnull) discharged. -/
theorem sampleVecZ [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Sample_vec_3beaba58.offset) SampleVec.Pre SVz.PostZ :=
  SVz.specZ (X86.Code.F.Sample_vec_3beaba58.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (rustAllocNN h hlibc))
    (Spec.at_entry (X86.Code.F.Sample_373eccbb.placed h) X86.Code.F.Sample_373eccbb.entry_at (sample h))

/-- `ProverState::add_scalars` keeping `Alloc.RegInv`: its contract at its address in the program, `add_scalar`'s
discharged, libc's allocator succeeding. -/
theorem proverAddScalarsRg [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Add_scalars_7c6020c4.offset) AddScalars.Pre SOCS48.ASPost :=
  AddScalars.specRg (X86.Code.F.Add_scalars_7c6020c4.placed h)
    (Spec.at_entry (X86.Code.F.Add_scalar_364b598d.placed h) X86.Code.F.Add_scalar_364b598d.entry_at (proverAddScalar h hlibc))

end

end X86.Pilot
