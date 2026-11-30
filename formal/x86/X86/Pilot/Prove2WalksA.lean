module

public import X86.Spec.Kit
public meta import X86.Sym

/-!
# `StableProver::prove`: walks from directive 0 to 149

From `scripts/walkgen.py Prove_2` (its walks starting at 0 to 149, the cuts of the whole function), each long
check split by leaf state (`wI_okK`: the facts of leaf `K`, `wI_okK_J` its parts). Region 0 is the stack: 2464 bytes
up to the return address's end, the body's RSP at 16.
-/

namespace X86.Pilot.Prove2WalksA

open X86.Sym

@[expose] public section

end

end X86.Pilot.Prove2WalksA
