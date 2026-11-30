module

public import X86.Pilot.NC7Walks
public meta import X86.Code.F.New_call_d2ffa4e2
public meta import X86.Pilot.NC7Walks
public meta import X86.Sym

/-!
# `New_call_7`'s callocs and committed inputs' walks, their leaves decided

`NC7Walks`' walks of these directives again (a walk state of another module does not unfold), each leaf state's
registers (changed, then kept) and writes decided. Trap leaves (`ud2`) have no facts.
-/

namespace X86.Pilot.NC7Facts1

open X86.Sym X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks

@[expose] public section

end

end X86.Pilot.NC7Facts1
