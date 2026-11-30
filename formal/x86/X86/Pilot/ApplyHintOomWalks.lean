module

public import X86.Pilot.ApplyHintWalks
public meta import X86.Code.F.Execute_apply_hint_73260f48
public meta import X86.Sym

/-!
# `cpu::execute::apply_hint`, the shared `Fault::OutOfMemory` tail: its walks

`.L_6` (directive 695) writes `Fault::OutOfMemory`'s tag 6 at frame offset 72 and calls `fault` on it; from the
return (700, `.L_62`) the box goes to RAX through the pops to `retq`. Region 0 is the frame, RSP 8 into it.
-/

namespace X86.Pilot.ApplyHint

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48

@[expose] public section

/-- RSP 8 into the frame. -/
def SF : SState := init [216] [(.rsp, .ptr 0 8)]

sym_walk wO := run code jumps [] 695 SF
sym_walk wR := run code jumps [] 700 SF

theorem wO_ok : (wO.S0.reg .rdi == some (.ptr 0 72) && wO.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym wO.S0.mem 0 72 4 == .lit 6 && writesWithin wO.S0 [(0, 0, 8), (0, 72, 76)] &&
    wO.S0.regions == [216]) = true := by decide +kernel

theorem wR_ok : (wR.S0.reg .rsp == some (.ptr 0 216) && popsOk wR.S0 0 pushes && wR.S0.reg .rax == some (.reg .rax) &&
    writesWithin wR.S0 [] && wR.S0.regions == [216]) = true := by decide +kernel

end

end X86.Pilot.ApplyHint
