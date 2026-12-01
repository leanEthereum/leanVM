module

public import X86.Pilot.Drop4Spec
public import X86.Code.Placed

/-!
# The drop of `Vec<(u32, Vec<RHint>)>` in the program

`<Vec<(u32, Vec<RHint>)> as Drop>::drop` (`Drop4`, an inner loop dispatching on each `RHint`'s tag through
`.LJTI92_0`) at its address in the program, libc's `free` assumed.
-/

namespace X86.Pilot

@[expose] public section

/-- `<Vec<(u32, Vec<RHint>)> as Drop>::drop`: each element's `RHint` buffers (by tag) and its outer buffer, freed:
its contract at its address in the program, libc's `free` assumed. -/
theorem drop_d4 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Drop_41d1754b.offset) Drop4.Pre Drop4.Post :=
  Drop4.spec (X86.Code.F.Drop_41d1754b.placed h) hlibc.free

end

end X86.Pilot
