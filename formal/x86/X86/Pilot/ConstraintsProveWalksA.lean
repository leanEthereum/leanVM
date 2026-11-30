module

public import X86.Spec.Kit
public import X86.Code.F.Constraints_prove_cc680035
public import X86.Code.F.New_call_f5c4ae36
public import X86.Code.F.New_call_9c1f59df
public import X86.Code.F.New_call_50580ca7
public meta import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Sym

/-!
# The walks of `Constraints_prove` (`constraints::prove`) from directive 0 to 86

Drafted by `scripts/walkgen.py Constraints_prove --cuts 44,71,406,520`, split by phase. Walk `wI` starts at
directive `I`; the cuts are the loop heads (10, 36, 54, 102, 156, 159, 366, 512, 656, 766, 819), the joins (44,
71, 406, 520), the division (686) and the restore (834). Region 0 is the stack: the pushes and the return address
(56 bytes) in the entry and exit walks, the frame aligned to 32 bytes (832 bytes below its base) in the others;
further regions are the aliases each walk's accesses need. Each `wI_ok` decides the leaves' registers, writes and
regions.
-/

namespace X86.Pilot.ConstraintsProveWalksA

open X86.Sym X86.Code.F.Constraints_prove_cc680035

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry. -/
def S0 : SState := init [56] [(.rsp, .ptr 0 48)]
/-- Walk `w10` from directive 10, `movq %r9, 312(%rsp)`; regions 1 at `.reg .rsi`. -/
def S10 : SState := ((init [832, 88] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rsi) 1 0
/-- Walk `w36` from directive 36, `.LConstraints_prove_cc680035_5:`; regions 1 at `.reg .rcx`. -/
def S36 : SState := ((init [832, 8] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rcx) 1 0
/-- Walk `w44` from directive 44, `.LConstraints_prove_cc680035_6:`. -/
def S44 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w50` from directive 50, `testq %rax, %rax`. -/
def S50 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w54` from directive 54, `.LConstraints_prove_cc680035_8:`; regions 1 at `.reg .r14`, 2 at `.bin .add .W64 (.reg
.r13) (.reg .rax)`. -/
def S54 : SState := (((init [832, 88, 72] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r14) 1 0).withAlias
    (.bin .add .W64 (.reg .r13) (.reg .rax)) 2 0
/-- Walk `w71` from directive 71, `.LConstraints_prove_cc680035_10:`. -/
def S71 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w83` from directive 83, `leaq 584(%rsp), %rdi`. -/
def S83 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w86` from directive 86, `testq %rbx, %rbx`; regions 1 at `.load 0 648 8`. -/
def S86 : SState := ((init [832, 48] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.load 0 648 8) 1 0

sym_walk w0 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 0 S0
sym_walk w10 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 10 S10
sym_walk w36 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 36 S36
sym_walk w44 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 44 S44
sym_walk w50 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 50 S50
sym_walk w54 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 54 S54
sym_walk w71 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 71 S71
sym_walk w83 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 83 S83
sym_walk w86 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 86 S86

end

end X86.Pilot.ConstraintsProveWalksA
