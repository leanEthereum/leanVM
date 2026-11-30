module

public import X86.Pilot.ExecScalarsXorWalks
public meta import X86.Pilot.ExecScalarsXorWalks
public meta import X86.Code.F.Execute_execute_scalars_3f9f3033
public meta import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: the `DEREF` arm's walks

Region 0 is the frame from its return slot (`SF`). `wD1`: the arm (441), the mode byte's word at frame word 16, the
cell's bound check (734, a cut), `Mem::read(a1)` (back at 451). `wD9`: after the mode's write (851, `_127`), the three
cells at frame offset 64 (`a1` from frame word 416, `a2` from R12, `a3` from frame word 8), table 3 in RBX, then
`bump_access_counts` (back at 864, `XD`'s cut).
-/

namespace X86.Pilot.ExecScalarsXor

open X86 X86.Sym X86.Code.F.Execute_execute_scalars_3f9f3033

@[expose] public section

sym_walk wD1 := run code jumps [734] 441 SF
end

end X86.Pilot.ExecScalarsXor
