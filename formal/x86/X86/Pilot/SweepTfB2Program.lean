module

public import X86.Pilot.SweepTfBProgram
public import X86.Pilot.SweepLMC3Program
public import X86.Pilot.LayLvFin

/-!
# Sweep TfB in the program, `layers` discharged

`AdditiveNttF64::layers` by `Lay.specLv` (its contract with the registry's entries at data memory kept,
`TfB.LayPost`), and `transform_block`'s contract with it discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- `AdditiveNttF64::layers` keeping the registry's entries at data memory: its contract at its address in the
program, `__rust_alloc`'s, `twiddle`'s, `butterfly`'s and `free`'s discharged, libc's allocator succeeding. -/
theorem layersLv [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Layers_5895b2a7.offset) Lay.Pre TfB.LayPost :=
  Lay.specLv (X86.Code.F.Layers_5895b2a7.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at (rustAllocNN h hlibc))
    (Spec.at_entry (X86.Code.F.Twiddle_df208b16.placed h) X86.Code.F.Twiddle_df208b16.entry_at (twiddle h))
    (Spec.at_entry (X86.Code.F.Ntt_butterfly_924a78d6.placed h) X86.Code.F.Ntt_butterfly_924a78d6.entry_at (nttButterfly h))
    hlibc.free

/-- `layersLv` at `layers`' label, as `transform_block` calls it. -/
theorem layersLvAt [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Labels.label TfB.lyL) Lay.Pre TfB.LayPost :=
  Spec.at_entry (X86.Code.F.Layers_5895b2a7.placed h) X86.Code.F.Layers_5895b2a7.entry_at (layersLv h hlibc)

/-- `AdditiveNttF64::transform_block::<[u8; 32]>` (`stable_pcs::ntt`): its contract at its address in the program,
every callee's discharged (`layers`' by `layersLvAt`), libc's allocator succeeding. -/
theorem transformBlock' [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Transform_block_d4d1c2fa.offset) TfB.Pre TfB.Post :=
  transformBlock h hlibc (layersLvAt h hlibc)

end

end X86.Pilot
