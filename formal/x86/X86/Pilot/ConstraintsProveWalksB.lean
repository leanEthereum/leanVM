module

public import X86.Spec.Kit
public import X86.Code.F.Constraints_prove_cc680035
public import X86.Code.F.New_call_f5c4ae36
public import X86.Code.F.New_call_9c1f59df
public import X86.Code.F.New_call_50580ca7
public meta import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Sym

/-!
# The walks of `Constraints_prove` (`constraints::prove`) from directive 102 to 159

Drafted by `scripts/walkgen.py Constraints_prove --cuts 44,71,406,520`, split by phase. Walk `wI` starts at
directive `I`; the cuts are the loop heads (10, 36, 54, 102, 156, 159, 366, 512, 656, 766, 819), the joins (44,
71, 406, 520), the division (686) and the restore (834). Region 0 is the stack: the pushes and the return address
(56 bytes) in the entry and exit walks, the frame aligned to 32 bytes (832 bytes below its base) in the others;
further regions are the aliases each walk's accesses need. Each `wI_ok` decides the leaves' registers, writes and
regions.
-/

namespace X86.Pilot.ConstraintsProveWalksB

open X86.Sym X86.Code.F.Constraints_prove_cc680035

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w102` from directive 102, `.LConstraints_prove_cc680035_30:`. -/
def S102 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w156` from directive 156, `.LConstraints_prove_cc680035_31:`. -/
def S156 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w159` from directive 159, `.LConstraints_prove_cc680035_32:`; regions 1 at `.reg .r13`, 2 at `.load 0 56 8`, 3 at
`.load 1 24 8`. -/
def S159 : SState := ((((init [832, 56, 16, 64] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r13) 1
    0).withAlias (.load 0 56 8) 2 0).withAlias (.load 1 24 8) 3 0

sym_walk w102 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 102
    S102
sym_walk w156 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 156
    S156
sym_walk w159 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 159
    S159

end

end X86.Pilot.ConstraintsProveWalksB
