module

public import X86.Pilot.Program
public import X86.Pilot.LayEntry
public import X86.Code.F.Layers
public import X86.Code.F.Twiddle
public import X86.Code.F.Ntt_butterfly
public import X86.Code.F.Rustc_rust_alloc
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
theorem layers [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Layers.offset) Lay.Pre Lay.Post :=
  Lay.spec (X86.Code.F.Layers.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at (rustAllocNN h hlibc))
    (Spec.at_entry (X86.Code.F.Twiddle.placed h) X86.Code.F.Twiddle.entry_at (twiddle h))
    (Spec.at_entry (X86.Code.F.Ntt_butterfly.placed h) X86.Code.F.Ntt_butterfly.entry_at (nttButterfly h))
    hlibc.free

end

end X86.Pilot
