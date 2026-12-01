module

public import X86.Pilot.GrowNNProgram
public import X86.Pilot.SweepHProgram
public import X86.Pilot.TryMap

/-!
# Sweep V in the program

`[&[Block]; 3]::map(layout)` at its address, libc's allocators assumed to succeed.
-/

namespace X86.Pilot

@[expose] public section

/-- `[&[Block]; 3]::map(layout)` (`Try_map`): its contract at its address in the program, `__rust_alloc`'s and
`stack_offsets`' contracts discharged, libc's allocators succeeding. -/
theorem blocksMapLayout [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Try_map_cffc5a46.offset) TryMap.Pre TryMap.Post :=
  TryMap.spec (X86.Code.F.Try_map_cffc5a46.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (GrowNN.rustAlloc h hlibc))
    (Spec.at_entry (X86.Code.F.Multilinear_stack_offsets_1bbfae70.placed h) X86.Code.F.Multilinear_stack_offsets_1bbfae70.entry_at
      (multilinearStackOffsets h hlibc))
    hlibc.free

end

end X86.Pilot
