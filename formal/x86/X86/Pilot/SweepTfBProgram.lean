module

public import X86.Pilot.Program
public import X86.Pilot.LeafHashProgram
public import X86.Pilot.TfBSteps
public import X86.Code.F.Transform_block
public import X86.Code.F.Transform_in_cache
public import X86.Code.F.Commit_words_closure_0
public import X86.Code.F.Rustc_rust_alloc
public import X86.Code.Placed

/-!
# Sweep TfB in the program

`AdditiveNttF64::transform_block::<[u8; 32]>` (`Transform_block`) by `TfB.spec`: `transform_in_cache`,
`commit_words`' closure (`done`), `__rust_alloc` and libc's `free` discharged; `layers`' contract, with its registry
fact (`TfB.LayPost`), a hypothesis until `layers` is proved.
-/

namespace X86.Pilot

@[expose] public section

/-- `AdditiveNttF64::transform_block::<[u8; 32]>` (`stable_pcs::ntt`): its contract at its address in the program,
`transform_in_cache`'s, `commit_words`' closure's, `__rust_alloc`'s and `free`'s discharged, given `layers`'. -/
theorem transformBlock [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hly : Spec (Labels.label TfB.lyL) Lay.Pre TfB.LayPost) :
    Spec (Host.addrOf X86.Code.F.Transform_block.offset) TfB.Pre TfB.Post :=
  TfB.spec (X86.Code.F.Transform_block.placed h)
    (Spec.at_entry (X86.Code.F.Transform_in_cache.placed h) X86.Code.F.Transform_in_cache.entry_at
      (transformInCache h))
    (Spec.at_entry (X86.Code.F.Commit_words_closure_0.placed h) X86.Code.F.Commit_words_closure_0.entry_at
      (commitWordsClosure h hlibc))
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at (rustAllocNN h hlibc))
    hly hlibc.free

end

end X86.Pilot
