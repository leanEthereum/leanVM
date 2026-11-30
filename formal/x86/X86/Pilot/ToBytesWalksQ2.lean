module

public import X86.Pilot.ToBytesWalksA
public meta import X86.Pilot.ToBytesWalksA
public meta import X86.Sym

/-!
# The walks of `write_phase`'s positions and header
-/

namespace X86.Pilot.ToBytesWalksA

open X86.Sym

@[expose] public section

/-- The binary's `u32` conversion, its fallback in a register. -/
def cvtR (x : Sym) (r : Reg64) : Sym :=
  .ite (.not (.cmp .eq .W64 (.bin .and .W64 (.bin .shr .W64 x (.lit 32)) (.bin .shr .W64 x (.lit 32))) (.lit 0)))
    (.reg r) (.bin .shl .W64 x (.lit 32))

end

end X86.Pilot.ToBytesWalksA
