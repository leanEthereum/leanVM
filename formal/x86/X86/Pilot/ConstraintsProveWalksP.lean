module

public import X86.Spec.Kit
public import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Sym

/-!
# `constraints::prove`: the round polynomial's first walk, cut at 537 and 570

`w520` reaches two calls of `field::mul` with different return addresses; cut at the branch on `zeta_m = 0`:
`w520p` (520 to 537, `zeta_m ≠ 0`, or 570, `zeta_m = 0`; the `eq` table's length halved; the bounds check), `w537`
and `w570` (each to its `field::mul`).
-/

namespace X86.Pilot.ConstraintsProveWalksP

open X86.Sym X86.Code.F.Constraints_prove_cc680035

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def S520p : SState := ((init [832, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.load 0 56 8) 1 0
def S0p : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5

end

end X86.Pilot.ConstraintsProveWalksP
