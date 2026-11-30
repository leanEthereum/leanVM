module

public import X86.Spec.Kit
public import X86.Code.F.Constraints_prove_cc680035
public import X86.Code.F.New_call_f5c4ae36
public import X86.Code.F.New_call_9c1f59df
public import X86.Code.F.New_call_50580ca7
public meta import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Sym

/-!
# The walks of `Constraints_prove` (`constraints::prove`) from directive 618 to 687

Drafted by `scripts/walkgen.py Constraints_prove --cuts 44,71,406,520`, split by phase. Walk `wI` starts at
directive `I`; the cuts are the loop heads (10, 36, 54, 102, 156, 159, 366, 512, 656, 766, 819), the joins (44,
71, 406, 520), the division (686) and the restore (834). Region 0 is the stack: the pushes and the return address
(56 bytes) in the entry and exit walks, the frame aligned to 32 bytes (832 bytes below its base) in the others;
further regions are the aliases each walk's accesses need. Each `wI_ok` decides the leaves' registers, writes and
regions.
-/

namespace X86.Pilot.ConstraintsProveWalksF

open X86.Sym X86.Code.F.Constraints_prove_cc680035

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w618` from directive 618, `movq %rbx, %rdi`. -/
def S618 : SState := (init [832] [(.r14, .ptr 0 552), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w620` from directive 620, `movq %rax, %rbx`. -/
def S620 : SState := (init [832] [(.r14, .ptr 0 552), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w627` from directive 627, `movq %rax, 96(%rsp)`. -/
def S627 : SState := (init [832] [(.r14, .ptr 0 552), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w634` from directive 634, `movq %rax, 40(%rsp)`; regions 1 at `.bin .add .W64 (.load 0 624 8) (.load 0
712 8)`, 2 at `.load 0 648 8`. -/
def S634 : SState := (((init [832, 16, 48] [(.r14, .ptr 0 552), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin
    .add .W64 (.load 0 624 8) (.load 0 712 8)) 1 0).withAlias (.load 0 648 8) 2 0
/-- Walk `w656` from directive 656, `.LConstraints_prove_cc680035_51:`; regions 1 at `.reg .r13`. -/
def S656 : SState := ((init [832, 72] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r13) 1 0
/-- Walk `w687` from directive 687, `movq %rsi, 200(%rsp)`. -/
def S687 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5

end

end X86.Pilot.ConstraintsProveWalksF
