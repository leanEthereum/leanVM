module

public import X86.Pilot.BSWalks
import all X86.Pilot.BSWalks
public import X86.Spec.CallFrame

/-!
# `deferred::bytecode_sums`: the exit walk's pops

The zero point's exit (walk `w177`'s return leaf) restores the six pushes from the frame's 184..232.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Pilot.BSWalks

@[expose] public section

/-- The pushes' slots. -/
def pops : List (Reg64 × Nat) := [(.rbx, 184), (.r12, 192), (.r13, 200), (.r14, 208), (.r15, 216), (.rbp, 224)]

theorem w177_pops : popsOk w177.S1 0 pops = true := by decide +kernel

end

end X86.Pilot.BS
