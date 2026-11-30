module

public import X86.Pilot.NC3Walks
public meta import X86.Pilot.NC3Walks
public meta import X86.Code.F.New_call_b312df2e
public meta import X86.Sym

/-!
# `product::polynomial`'s pool task (`New_call_3`): the fold's body's walks, the rows' heads

Row `r`'s head (145) to its first step's (152): `r + 1`, 8 and `320 r` to frame words 192, 104, 200.
-/

namespace X86.Pilot.NC3BodyWalks2

open X86.Sym X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks

@[expose] public section

def SH : SState := fr []
sym_walk wH := run code jumps [152] 145 SH

end

end X86.Pilot.NC3BodyWalks2
