module

public import X86.Pilot.NC3Walks
public meta import X86.Pilot.NC3Walks
public meta import X86.Code.F.New_call_3
public meta import X86.Sym

/-!
# `product::polynomial`'s pool task (`New_call_3`): the fold's body's walks, the rows' heads

Row `r`'s head (145) to its first step's (152): `r + 1`, 8 and `320 r` to frame words 192, 104, 200.
-/

namespace X86.Pilot.NC3BodyWalks2

open X86.Sym X86.Code.F.New_call_3 X86.Pilot.NC3Walks

@[expose] public section

def SH : SState := fr []
sym_walk wH := run code jumps [152] 145 SH

theorem wH_ok : (frOk wH.S0 && wH.S0.reg .rcx == some (.lit 8) && kp wH.S0 [.rbx, .r12, .r13, .r14, .rax] &&
    loadSym wH.S0.mem 0 192 8 == .bin .add .W64 (.reg .rcx) (.lit 1) && loadSym wH.S0.mem 0 104 8 == .lit 8 &&
    loadSym wH.S0.mem 0 200 8 == .reg .rax && writesWithin wH.S0 [(0, 104, 112), (0, 192, 208)] &&
    wH.S0.regions == [35584, 56]) = true := by decide +kernel

end

end X86.Pilot.NC3BodyWalks2
