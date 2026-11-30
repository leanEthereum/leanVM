module

public import X86.Pilot.NC3Walks
public meta import X86.Pilot.NC3Walks
public meta import X86.Code.F.New_call_3
public meta import X86.Sym

/-!
# `product::polynomial`'s pool task (`New_call_3`): the walk of a step's positions

Step `z`'s head (152) to its first `embed_run`'s (168): RAX (`js[0]`) to frame word 208, the five positions
`RAX + 64 c` to frame words 320 to 352 (the loop unrolled), copied to 256 to 288; R15 zero.
-/

namespace X86.Pilot.NC3BodyS152Walks

open X86.Sym X86.Code.F.New_call_3 X86.Pilot.NC3Walks

@[expose] public section

/-- RAX plus `64 c`, as the walk builds it. -/
def pS : Nat → Sym
  | 0 => .reg .rax
  | c + 1 => .bin .add .W64 (.lit 64) (pS c)

def SPos : SState := fr []
sym_walk wPos := run code jumps [168] 152 SPos

theorem wPos_ok : (frOk wPos.S0 && wPos.S0.reg .r15 == some (.lit 0) && kp wPos.S0 [.rbx, .r12, .r13, .r14] &&
    loadSym wPos.S0.mem 0 208 8 == .reg .rax &&
    (List.range 5).all (fun c => loadSym wPos.S0.mem 0 (256 + 8 * c) 8 == pS c) &&
    writesWithin wPos.S0 [(0, 208, 216), (0, 256, 296), (0, 320, 360)] && wPos.S0.regions == [35584, 56]) = true := by
  decide +kernel

end

end X86.Pilot.NC3BodyS152Walks
