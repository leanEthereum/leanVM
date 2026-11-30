module

public import X86.Spec.Kit
public import X86.Code.F.New_call_8b9d0ddb
public meta import X86.Code.F.New_call_8b9d0ddb
public meta import X86.Sym

/-!
# The walks of `New_call`, generated

Written by `scripts/walkgen.py New_call --cuts 1628` (the store a cut, so a branch's walks end at `AtJ`) and split over
`NewCall0W0` to `NewCall0W11`, each walk with its decided check (`w242_ok` in nine parts). Walk `wI` starts at
directive `I`; the cuts are the loop heads and the store. Region 0 is the stack: 3392 bytes up to the return address's
end, RSP at its offset in each walk. Further regions are the aliases each walk's accesses need. Four leaves are left
unexplained (`vmovups` through an alias at 693, 1102, 1378; a load at 2099): `.walkgen/New_call.txt` on the build copy.
-/

namespace X86.Pilot.NewCall0WBase

open X86.Sym X86.Code.F.New_call_8b9d0ddb

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

end

end X86.Pilot.NewCall0WBase
