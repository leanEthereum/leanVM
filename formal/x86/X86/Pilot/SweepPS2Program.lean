module

public import X86.Pilot.Program
public import X86.Pilot.Coarsen
public import X86.Code.F.Gkr_coarsen_2f593fe4
public import X86.Code.F.Rustc_rust_alloc_f38707ec
public import X86.Code.Placed

/-!
# Sweep PS2 in the program

`gkr::coarsen` (`Gkr_coarsen`) by `Coarsen.spec`, `__rust_alloc` discharged, libc's allocator succeeding.
-/

namespace X86.Pilot

@[expose] public section

/-- `stable_lean_vm_core::gkr::coarsen`: its contract at its address in the program, `__rust_alloc`'s discharged,
libc's allocator succeeding. -/
theorem gkrCoarsen [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Gkr_coarsen_2f593fe4.offset) Coarsen.Pre Coarsen.Post :=
  Coarsen.spec (X86.Code.F.Gkr_coarsen_2f593fe4.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk))

end

end X86.Pilot
