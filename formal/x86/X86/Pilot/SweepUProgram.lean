module

public import X86.Code.Placed
public import X86.Pilot.NC38

/-!
# Sweep U in the program

`multilinear::eq_table`'s pool task (`New_call_38`) by `NC38.spec`, hypothesis-free.
-/

namespace X86.Pilot

@[expose] public section

/-- The pool task of `multilinear::eq_table` (`stable_primitives::multilinear`), `out[i] = high[i >> 10] *
low[i % low.len()]`: its contract at its address in the program. -/
theorem newCall38 [XHost] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_38.offset) NC38.Pre NC38.Post :=
  NC38.spec (X86.Code.F.New_call_38.placed h)

end

end X86.Pilot
