module

public import X86.Pilot.NodeAggWalks
public meta import X86.Code.F.Node_aggregate_with_457a6d33
public meta import X86.Sym

/-!
# `Node_aggregate_with`: the walks of the plans (383 on)

RBP holds the leanXMSS claims' block (no frame pointer); region 0 is the frame from `G - 32`. The plans' error exits
(492, 496) and the empty coverage's error (724) are cuts, refuted where reached.
-/

namespace X86.Pilot.NodeAggWalks

open X86.Sym X86.Code.F.Node_aggregate_with_457a6d33

@[expose] public section

/-- The plans' cuts: the error tail, both plans' returns, the coverage checked (474), the errors, `dispatch`'s
setup (691). -/
def cutsP : List Nat := [28, 398, 432, 474, 492, 496, 691, 724]

def P383 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4

sym_walk wP383 := run code jumps cutsP 383 P383

end

end X86.Pilot.NodeAggWalks
