module

public import X86.Spec.Kit
public import X86.Code.F.Leaf_prove_balance_bdf7219a
public meta import X86.Code.F.Leaf_prove_balance_bdf7219a
public meta import X86.Sym

/-!
# `prove_balance`: walks of the levels' drop with no layer left (`.L…_94`, 1410)

Walk `wD t` runs tree `t`'s turn of the drop loop from 1410 with R14 the literal `t` (its levels' header at frame
`1728 + 24 t`): an empty vector's elements are not visited (the turn to 1416 is refuted by its length, zero), its
block freed (`free`, back at 1429) or not, then the next turn or, after the third, the claims' empty vector at frame
1408 and the boundary's cut (1441). Walk `wE t` goes on from 1429. Region 0 is the frame from `B - 32`.
-/

namespace X86.Pilot.LeafBalanceDW

open X86.Sym X86.Code.F.Leaf_prove_balance_bdf7219a

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The start: the frame, R14 the tree. -/
def SD (t : Nat) : SState := (init [2400] [(.rsp, .ptr 0 32), (.r14, .lit t)]).withAlign 0 5

end

end X86.Pilot.LeafBalanceDW
