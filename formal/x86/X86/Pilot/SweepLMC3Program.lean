module

public import X86.Pilot.Program
public import X86.Pilot.LayEntry
public import X86.Code.F.Layers_5895b2a7
public import X86.Code.F.Twiddle_df208b16
public import X86.Code.F.Ntt_butterfly_924a78d6
public import X86.Code.F.Rustc_rust_alloc_f38707ec
public import X86.Code.Placed

/-!
# Sweep LMC3 in the program

`AdditiveNttF64::layers` (`Layers`) by `Lay.spec`: `__rust_alloc`, `twiddle`, `butterfly` and `free` discharged,
libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `AdditiveNttF64::layers`, layers `layer..layer + g` over `2^g` equal runs: its contract at its address in the
program, `__rust_alloc`'s, `twiddle`'s, `butterfly`'s and `free`'s discharged, libc's allocator succeeding. -/
theorem layers [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Layers_5895b2a7.offset) Lay.Pre Lay.Post :=
  Lay.spec (X86.Code.F.Layers_5895b2a7.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at (rustAllocNN h hlibc))
    (Spec.at_entry (X86.Code.F.Twiddle_df208b16.placed h) X86.Code.F.Twiddle_df208b16.entry_at (twiddle h))
    (Spec.at_entry (X86.Code.F.Ntt_butterfly_924a78d6.placed h) X86.Code.F.Ntt_butterfly_924a78d6.entry_at (nttButterfly h))
    hlibc.free

end

end X86.Pilot
