module

public import X86.Auto.ADSTpl
public meta import X86.Auto.ADSTpl

/-!
# `aggregate_deferred_claims`, step `c458`: the phase skeleton

From the loop head's frozen template (`t458`) to the return of `round`: one cut, the call's return.
-/

namespace X86.Auto.ADS

open X86 X86.Sym X86.Cfg X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

/-- The high round's call, from the interface template. -/
def sk458 : Skel where
  code := code
  jumps := jumps
  fsz := 800
  entry := t458
  named := ids 19 40
  regions := regs
  stack := some (18, 2)
  heap := [hS]
  dirty := [(0, 80, 176), (0, 192, 752)]
  cuts := [.callRet (cl 31) []]

auto_cuts [r1] := sk458

end

end X86.Auto.ADS
