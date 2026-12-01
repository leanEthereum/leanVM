module

public import X86.Pilot.DropPgmSpec
public import X86.Pilot.DropCall4Program

/-!
# The drop glue of `Program` in the program

`core::ptr::drop_glue::<isa::program::Program>` (`DropPgm`: a string, `Drop4` on a `Vec<(u32, Vec<RHint>)>`, a loop
over strings, three buffers, and for tag 0 nested loops) at its address in the program, libc's `free` assumed.
-/

namespace X86.Pilot

@[expose] public section

/-- The drop glue of `Program`: every block it owns freed: its contract at its address in the program, libc's `free`
assumed. -/
theorem drop_program [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_5d7b6841.offset) DropPgm.Pre DropPgm.Post :=
  DropPgm.spec (X86.Code.F.Ptr_drop_glue_5d7b6841.placed h) hlibc.free
    (Spec.at_entry (X86.Code.F.Drop_41d1754b.placed h) X86.Code.F.Drop_41d1754b.entry_at (drop_d4 h hlibc))

end

end X86.Pilot
