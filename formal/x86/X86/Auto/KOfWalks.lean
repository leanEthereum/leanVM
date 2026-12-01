module

public import X86.Auto.Cuts
public import X86.Auto.Leaf
public import X86.Code.F.Of_6f595a76
public meta import X86.Code.F.Of_6f595a76
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `KeccakOp::of` (`Of_6f595a76`): the entry's cut and walk

No frame: the function pushes nothing and calls nothing. The caller's regions are the `Op` (RSI, 40 bytes) and the
`KeccakOp` (RDI, 36 bytes). The walk reaches the return (tag 5) and the trap (any other tag).
-/

namespace X86.Auto.KOf

open X86 X86.Sym X86.Cfg X86.Code.F.Of_6f595a76

@[expose] public section

def cE : Cut2H := entryCut code jumps 0 [(4, 40), (5, 36)]

auto_walk wE := run code jumps (heads code jumps) 0 cE.toCut2.S

/-- The record's offsets are the `Op`'s bytes 4 to 35; its flag bytes are the `Op`'s bytes 1 to 3. -/
theorem copyA : copyOk wE.S1.mem 2 0 1 4 32 = true := by decide +kernel
theorem copyB : copyOk wE.S1.mem 2 32 1 1 3 = true := by decide +kernel

end

end X86.Auto.KOf
