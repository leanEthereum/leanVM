module

public import X86.Auto.Cuts
public import X86.Auto.Leaf
public import X86.Code.F.Grind_from_9406dc17
public meta import X86.Code.F.Grind_from_9406dc17
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `grind_from` at `bits = 0` (`Grind_from_9406dc17`): the entry's cut and walk

The frame: six pushes, 504 bytes and a callee's return address (560 bytes below the return address). The walk from
the entry reaches the return (`bits = 0`), the trap (`bits ≥ 64`) and the search (`memcpy`, `bits ≠ 0`).
-/

namespace X86.Auto.GrZ

open X86 X86.Sym X86.Cfg X86.Code.F.Grind_from_9406dc17

@[expose] public section

def cE : Cut2H := entryCut code jumps 560 []

auto_walk wE := run code jumps (heads code jumps) 0 cE.toCut2.S

end

end X86.Auto.GrZ
