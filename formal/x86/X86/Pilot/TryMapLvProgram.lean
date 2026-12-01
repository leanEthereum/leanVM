module

public import X86.Pilot.TryMapLv
public import X86.Pilot.SweepVProgram

/-!
# `[&[Block]; 3]::map(layout)` with the registry kept, in the program

`TryMapLv.specLv` at `Try_map`'s address: `__rust_alloc`, `stack_offsets` (`Mso.specLv`, `vec![0u64; n]` discharged)
and `free` discharged, libc's allocators succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `[&[Block]; 3]::map(layout)` (`Try_map`) at its address in the program: `TryMap.Post`, every registry entry at a
data byte of the entry kept, the three layouts' offsets blocks live with their sizes; libc's allocators succeeding. -/
theorem blocksMapLayoutLv [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Try_map_cffc5a46.offset) TryMap.Pre TryMapLv.PostLv :=
  TryMapLv.specLv (X86.Code.F.Try_map_cffc5a46.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (GrowNN.rustAlloc h hlibc))
    (Spec.at_entry (X86.Code.F.Multilinear_stack_offsets_1bbfae70.placed h) X86.Code.F.Multilinear_stack_offsets_1bbfae70.entry_at
      (Mso.specLv (X86.Code.F.Multilinear_stack_offsets_1bbfae70.placed h)
        (Spec.at_entry (X86.Code.F.Vec_from_elem_global_cd222801.placed h) X86.Code.F.Vec_from_elem_global_cd222801.entry_at
          (fromElemU64 h hlibc))))
    hlibc.free

end

end X86.Pilot
