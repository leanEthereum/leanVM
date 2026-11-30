module

public import X86.Spec.Kit
public import X86.Code.F.Constraints_prove_cc680035
public import X86.Code.F.New_call_f5c4ae36
public import X86.Code.F.New_call_9c1f59df
public import X86.Code.F.New_call_50580ca7
public meta import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Sym

/-!
# The walks of `Constraints_prove` (`constraints::prove`) from directive 444 to 591

Drafted by `scripts/walkgen.py Constraints_prove --cuts 44,71,406,520`, split by phase. Walk `wI` starts at
directive `I`; the cuts are the loop heads (10, 36, 54, 102, 156, 159, 366, 512, 656, 766, 819), the joins (44,
71, 406, 520), the division (686) and the restore (834). Region 0 is the stack: the pushes and the return address
(56 bytes) in the entry and exit walks, the frame aligned to 32 bytes (832 bytes below its base) in the others;
further regions are the aliases each walk's accesses need. Each `wI_ok` decides the leaves' registers, writes and
regions.
-/

namespace X86.Pilot.ConstraintsProveWalksE

open X86.Sym X86.Code.F.Constraints_prove_cc680035

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w444` from directive 444, `movq %rdx, %rcx`. -/
def S444 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w451` from directive 451, `movq %rbx, %r8`. -/
def S451 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w477` from directive 477, `xorq %rax, %r14`. -/
def S477 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w486` from directive 486, `xorq %rax, 296(%rsp)`. -/
def S486 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w512` from directive 512, `.LConstraints_prove_cc680035_41:`; regions 1 at `.bin .add .W64 (.reg .rdi) (.reg
.r8)` -8, 2 at `.bin .add .W64 (.reg .rsi) (.reg .r8)` -8. -/
def S512 : SState := (((init [832, 16, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.reg .rdi)
    (.reg .r8)) 1 8).withAlias (.bin .add .W64 (.reg .rsi) (.reg .r8)) 2 8
/-- Walk `w520` from directive 520, `.LConstraints_prove_cc680035_42:`; regions 1 at `.load 0 56 8`. -/
def S520 : SState := ((init [832, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.load 0 56 8) 1 0
/-- Walk `w545` from directive 545, `movq %rax, %rcx`. -/
def S545 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w558` from directive 558, `movq %rdx, %rcx`. -/
def S558 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w564` from directive 564, `movq %r12, %rbx`. -/
def S564 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w580` from directive 580, `movq %rax, 88(%rsp)`. -/
def S580 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w591` from directive 591, `xorq %r13, %rax`. -/
def S591 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5

sym_walk w444 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 444
    S444
sym_walk w451 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 451
    S451
sym_walk w477 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 477
    S477
sym_walk w486 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 486
    S486
end

end X86.Pilot.ConstraintsProveWalksE
