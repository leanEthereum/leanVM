module

public import X86.Pilot.NC7Walks
public meta import X86.Code.F.New_call_d2ffa4e2
public meta import X86.Pilot.NC7Walks
public meta import X86.Sym

/-!
# `New_call_7`'s output, round, θ setup, latch, free and task-end walks, their leaves decided

`NC7Walks`' walks of these directives again (a walk state of another module does not unfold), each leaf state's
registers (changed, then kept) and writes decided. Trap leaves (`ud2`) have no facts.
-/

namespace X86.Pilot.NC7Facts3

open X86.Sym X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks

@[expose] public section

sym_walk yF2 := run code jumps [] 42 SF
sym_walk yG := run code jumps [58, 593] 44 SO
end

end X86.Pilot.NC7Facts3
