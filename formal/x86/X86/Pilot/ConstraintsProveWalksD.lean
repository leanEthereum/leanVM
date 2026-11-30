module

public import X86.Spec.Kit
public import X86.Code.F.Constraints_prove_cc680035
public import X86.Code.F.New_call_f5c4ae36
public import X86.Code.F.New_call_9c1f59df
public import X86.Code.F.New_call_50580ca7
public meta import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Sym

/-!
# The walks of `Constraints_prove` (`constraints::prove`) from directive 330 to 413

Drafted by `scripts/walkgen.py Constraints_prove --cuts 44,71,406,520`, split by phase. Walk `wI` starts at
directive `I`; the cuts are the loop heads (10, 36, 54, 102, 156, 159, 366, 512, 656, 766, 819), the joins (44,
71, 406, 520), the division (686) and the restore (834). Region 0 is the stack: the pushes and the return address
(56 bytes) in the entry and exit walks, the frame aligned to 32 bytes (832 bytes below its base) in the others;
further regions are the aliases each walk's accesses need. Each `wI_ok` decides the leaves' registers, writes and
regions.
-/

namespace X86.Pilot.ConstraintsProveWalksD

open X86.Sym X86.Code.F.Constraints_prove_cc680035

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w330` from directive 330, `movq %rax, %rcx`. -/
def S330 : SState := (init [832] [(.rbx, .ptr 0 352), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w353` from directive 353, `cmpq $0, 64(%rsp)`. -/
def S353 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w366` from directive 366, `.LConstraints_prove_cc680035_76:`; regions 1 at `.reg .rcx`. -/
def S366 : SState := ((init [832, 48] [(.r8, .ptr 0 400), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rcx) 1 0
/-- Walk `w406` from directive 406, `.LConstraints_prove_cc680035_79:`; regions 1 at `.reg .r12`. -/
def S406 : SState := ((init [832, 72] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r12) 1 0
/-- Walk `w413` from directive 413, `.LConstraints_prove_cc680035_81:`; regions 1 at `.reg .r12`. -/
def S413 : SState := ((init [832, 72] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r12) 1 0

sym_walk w330 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 330
    S330
sym_walk w353 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 353
    S353
sym_walk w366 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 366
    S366
sym_walk w406 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 406
    S406
sym_walk w413 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 413
    S413

end

end X86.Pilot.ConstraintsProveWalksD
