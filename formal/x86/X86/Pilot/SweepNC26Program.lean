module

public import X86.Pilot.Program
public import X86.Pilot.NC26
public import X86.Pilot.NC27
public import X86.Pilot.SweepTfB2Program
public import X86.Pilot.TfBK
public import X86.Code.F.Transform_in_cache
public import X86.Code.F.Commit_words_closure_0
public import X86.Code.F.New_call_27
public import X86.Code.F.Transform_block
public import X86.Code.F.Layers
public import X86.Code.F.New_call_26
public import X86.Code.F.Twiddle
public import X86.Code.F.Ntt_butterfly
public import X86.Code.F.Rustc_rust_alloc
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
theorem layersK [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Layers.offset) Lay.Pre NC26.LayPost :=
  NC26.specK (X86.Code.F.Layers.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at (rustAllocNN h hlibc))
    (Spec.at_entry (X86.Code.F.Twiddle.placed h) X86.Code.F.Twiddle.entry_at (twiddle h))
    (Spec.at_entry (X86.Code.F.Ntt_butterfly.placed h) X86.Code.F.Ntt_butterfly.entry_at (nttButterfly h))
    hlibc.free

/-- `top_layers`' pool task (`New_call_26`): `layers` on each task's runs of the range, at its address in the program,
`layers`' contract discharged, libc's allocator succeeding. -/
theorem newCall26 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.New_call_26.offset) NC26.Pre NC26.Post :=
  NC26.spec (X86.Code.F.New_call_26.placed h)
    (Spec.at_entry (X86.Code.F.Layers.placed h) X86.Code.F.Layers.entry_at (layersK h hlibc))

/-- `transform`'s pool task (`New_call_27`): `transform_block` on each task's block of the range, every block
`num_ntts * 2^R` words, at its address in the program, `transform_block`'s contract discharged, libc's allocator
succeeding. -/
theorem newCall27 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (R : Nat) :
    Spec (Host.addrOf X86.Code.F.New_call_27.offset) (NC27.Pre R) (NC27.Post R) :=
  NC27.spec (X86.Code.F.New_call_27.placed h)
    (Spec.at_entry (X86.Code.F.Transform_block.placed h) X86.Code.F.Transform_block.entry_at
      (transformBlock' h hlibc))

/-- `AdditiveNttF64::transform_block::<[u8; 32]>` with the registry's entries at the entry's data memory kept, at its
address in the program, every callee's discharged, libc's allocator succeeding. -/
theorem transformBlockK [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Transform_block.offset) TfB.Pre (fun m m' => TfB.Post m m' ∧ RegKept m m') :=
  TfB.specK (X86.Code.F.Transform_block.placed h)
    (Spec.at_entry (X86.Code.F.Transform_in_cache.placed h) X86.Code.F.Transform_in_cache.entry_at
      (transformInCache h))
    (Spec.at_entry (X86.Code.F.Commit_words_closure_0.placed h) X86.Code.F.Commit_words_closure_0.entry_at
      (commitWordsClosure h hlibc))
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at (rustAllocNN h hlibc))
    (layersLvAt h hlibc) hlibc.free

/-- `transform`'s pool task (`New_call_27`) with the registry's entries at the entry's data memory kept, at its
address in the program, `transform_block`'s contract (`transformBlockK`) discharged, libc's allocator succeeding. -/
theorem newCall27K [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (R : Nat) :
    Spec (Host.addrOf X86.Code.F.New_call_27.offset) (NC27.Pre R) (NC27.PostK R) :=
  NC27.specK (X86.Code.F.New_call_27.placed h)
    (Spec.at_entry (X86.Code.F.Transform_block.placed h) X86.Code.F.Transform_block.entry_at
      (transformBlockK h hlibc))

end

end X86.Pilot
