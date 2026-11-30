module

public import X86.Pilot.NC3Walks
public meta import X86.Pilot.NC3Walks
public meta import X86.Code.F.New_call_b312df2e
public meta import X86.Sym

/-!
# `product::polynomial`'s pool task (`New_call_3`): the walk of a step's positions

Step `z`'s head (152) to its first `embed_run`'s (168): RAX (`js[0]`) to frame word 208, the five positions
`RAX + 64 c` to frame words 320 to 352 (the loop unrolled), copied to 256 to 288; R15 zero.
-/

namespace X86.Pilot.NC3BodyS152Walks

open X86.Sym X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks

@[expose] public section

/-- RAX plus `64 c`, as the walk builds it. -/
def pS : Nat → Sym
  | 0 => .reg .rax
  | c + 1 => .bin .add .W64 (.lit 64) (pS c)

def SPos : SState := fr []
sym_walk wPos := run code jumps [168] 152 SPos

end

end X86.Pilot.NC3BodyS152Walks
