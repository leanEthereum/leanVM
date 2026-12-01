module

public import X86.Pilot.SweepNC26Program
public import X86.Pilot.NC26RgSteps

/-!
# `top_layers`' pool task keeping the registry's invariant, in the program

`layersRg`: `AdditiveNttF64::layers` restoring the registry under `Alloc.RegInv` (`NC26.laySpecRg`). `newCall26Rg`:
`New_call_26` with `NC26.PostRg` (`NC26.specRg`), libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `AdditiveNttF64::layers` with `NC26.LayPostRg`, at its address in the program. -/
theorem layersRg [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Layers_5895b2a7.offset) Lay.Pre NC26.LayPostRg :=
  NC26.laySpecRg (X86.Code.F.Layers_5895b2a7.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at (rustAllocNN h hlibc))
    (Spec.at_entry (X86.Code.F.Twiddle_df208b16.placed h) X86.Code.F.Twiddle_df208b16.entry_at (twiddle h))
    (Spec.at_entry (X86.Code.F.Ntt_butterfly_924a78d6.placed h) X86.Code.F.Ntt_butterfly_924a78d6.entry_at (nttButterfly h))
    hlibc.free

/-- **`top_layers`' pool task (`New_call_26`) keeping `RegInv`**, at its address in the program. -/
theorem newCall26Rg [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.New_call_7e7516b8.offset) NC26.Pre NC26.PostRg :=
  NC26.specRg (X86.Code.F.New_call_7e7516b8.placed h)
    (Spec.at_entry (X86.Code.F.Layers_5895b2a7.placed h) X86.Code.F.Layers_5895b2a7.entry_at (layersRg h hlibc))

end

end X86.Pilot
