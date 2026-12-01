module

public import X86.Pilot.Program
public import X86.Pilot.NC26
public import X86.Pilot.NC27
public import X86.Pilot.SweepTfB2Program
public import X86.Pilot.TfBK
public import X86.Code.F.Transform_in_cache_c61cfb78
public import X86.Code.F.Commit_words_closure_0_6eccea46
public import X86.Code.F.New_call_5cc2dc65
public import X86.Code.F.Transform_block_d4d1c2fa
public import X86.Code.F.Layers_5895b2a7
public import X86.Code.F.New_call_7e7516b8
public import X86.Code.F.Twiddle_df208b16
public import X86.Code.F.Ntt_butterfly_924a78d6
public import X86.Code.F.Rustc_rust_alloc_f38707ec
public import X86.Code.Placed

/-!
# Sweep NC26 in the program

`AdditiveNttF64::layers` with the registry's entries at the entry's data memory kept (`layersK`, by `NC26.specK`),
`top_layers`' pool task `New_call_26` (`newCall26`, by `NC26.spec`) and `transform`'s pool task `New_call_27`
(`newCall27`, by `NC27.spec` over `transformBlock'`), libc's allocator succeeding. With the registry's entries at the
entry's data memory kept (`RegKept`, what `dispatch`'s allocating families ask): `transform_block` (`transformBlockK`,
by `TfB.specK`) and `New_call_27` (`newCall27K`, by `NC27.specK`).
-/

namespace X86.Pilot

open X86.Pilot.DispatchAlloc (RegKept)

@[expose] public section

/-- `AdditiveNttF64::layers`'s contract with `RegKept`, at its address in the program. -/
theorem layersK [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Layers_5895b2a7.offset) Lay.Pre NC26.LayPost :=
  NC26.specK (X86.Code.F.Layers_5895b2a7.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at (rustAllocNN h hlibc))
    (Spec.at_entry (X86.Code.F.Twiddle_df208b16.placed h) X86.Code.F.Twiddle_df208b16.entry_at (twiddle h))
    (Spec.at_entry (X86.Code.F.Ntt_butterfly_924a78d6.placed h) X86.Code.F.Ntt_butterfly_924a78d6.entry_at (nttButterfly h))
    hlibc.free

/-- `top_layers`' pool task (`New_call_26`): `layers` on each task's runs of the range, at its address in the program,
`layers`' contract discharged, libc's allocator succeeding. -/
theorem newCall26 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.New_call_7e7516b8.offset) NC26.Pre NC26.Post :=
  NC26.spec (X86.Code.F.New_call_7e7516b8.placed h)
    (Spec.at_entry (X86.Code.F.Layers_5895b2a7.placed h) X86.Code.F.Layers_5895b2a7.entry_at (layersK h hlibc))

/-- `transform`'s pool task (`New_call_27`): `transform_block` on each task's block of the range, every block
`num_ntts * 2^R` words, at its address in the program, `transform_block`'s contract discharged, libc's allocator
succeeding. -/
theorem newCall27 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (R : Nat) :
    Spec (Host.addrOf X86.Code.F.New_call_5cc2dc65.offset) (NC27.Pre R) (NC27.Post R) :=
  NC27.spec (X86.Code.F.New_call_5cc2dc65.placed h)
    (Spec.at_entry (X86.Code.F.Transform_block_d4d1c2fa.placed h) X86.Code.F.Transform_block_d4d1c2fa.entry_at
      (transformBlock' h hlibc))

/-- `AdditiveNttF64::transform_block::<[u8; 32]>` with the registry's entries at the entry's data memory kept, at its
address in the program, every callee's discharged, libc's allocator succeeding. -/
theorem transformBlockK [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Transform_block_d4d1c2fa.offset) TfB.Pre (fun m m' => TfB.Post m m' ∧ RegKept m m') :=
  TfB.specK (X86.Code.F.Transform_block_d4d1c2fa.placed h)
    (Spec.at_entry (X86.Code.F.Transform_in_cache_c61cfb78.placed h) X86.Code.F.Transform_in_cache_c61cfb78.entry_at
      (transformInCache h))
    (Spec.at_entry (X86.Code.F.Commit_words_closure_0_6eccea46.placed h) X86.Code.F.Commit_words_closure_0_6eccea46.entry_at
      (commitWordsClosure h hlibc))
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at (rustAllocNN h hlibc))
    (layersLvAt h hlibc) hlibc.free

/-- `transform`'s pool task (`New_call_27`) with the registry's entries at the entry's data memory kept, at its
address in the program, `transform_block`'s contract (`transformBlockK`) discharged, libc's allocator succeeding. -/
theorem newCall27K [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (R : Nat) :
    Spec (Host.addrOf X86.Code.F.New_call_5cc2dc65.offset) (NC27.Pre R) (NC27.PostK R) :=
  NC27.specK (X86.Code.F.New_call_5cc2dc65.placed h)
    (Spec.at_entry (X86.Code.F.Transform_block_d4d1c2fa.placed h) X86.Code.F.Transform_block_d4d1c2fa.entry_at
      (transformBlockK h hlibc))

end

end X86.Pilot
