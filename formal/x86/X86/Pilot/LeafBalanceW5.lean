module

public import X86.Spec.Kit
public import X86.Code.F.Leaf_prove_balance_bdf7219a
public meta import X86.Code.F.Leaf_prove_balance_bdf7219a
public meta import X86.Sym

/-!
# `prove_balance`: walks `w787`, `w806`, `w835`, `w850`, `w852`, `w860`, `w872`, `w891`, `w898`, `w911`, `w924`,
`w934`

Walk `wI` starts at directive `I` of `Leaf_prove_balance`; the cuts are the loop heads, the frame's restores
and a join (`scripts/walkgen.py`). Region 0 is the frame (aligned to 32 bytes, its base 32 below RSP), or the
pushes and the return address in the entry and exit walks; further regions are the aliases each walk needs.
Each `wI_ok` decides the walk's leaves: registers, writes, regions.
-/

namespace X86.Pilot.LeafBalanceW5

open X86.Sym X86.Code.F.Leaf_prove_balance_bdf7219a

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w787` from directive 787, `.LLeaf_prove_balance_bdf7219a_103:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin
.mul .W64 (.reg .rcx) (.lit 8))`. -/
def S787 : SState := ((init [2400, 680] [(.rsi, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add
    .W64 (.ptr 0 32) (.bin .mul .W64 (.reg .rcx) (.lit 8))) 1 0
/-- Walk `w806` from directive 806, `.LLeaf_prove_balance_bdf7219a_105:`; regions 1 at `.reg .rcx`, 2 at `.load 1 0 8`, 3
at `.bin .add .W64 (.load 2 8 8) (.bin .shl .W64 (.bin .add .W64 (.bin .sub .W64 (.load 2 16 8) (.lit 1))
(.bin .mul .W64 (.bin .sub .W64 (.load 2 16 8) (.lit 1)) (.lit 2))) (.lit 4))`, 4 at `.bin .add .W64 (.ptr 0
32) (.bin .mul .W64 (.reg .rax) (.lit 8))`, 5 at `.bin .add .W64 (.bin .shl .W64 (.bin .add .W64 (.bin .sub
.W64 (.load 2 16 8) (.lit 1)) (.bin .mul .W64 (.bin .sub .W64 (.load 2 16 8) (.lit 1)) (.lit 2))) (.lit 4))
(.load 2 8 8)`. -/
def S806 : SState := ((((((init [2400, 8, 24, 8, 712, 48] [(.rsi, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0
    5).withAlias (.reg .rcx) 1 0).withAlias (.load 1 0 8) 2 0).withAlias (.bin .add .W64 (.load 2 8 8) (.bin .shl .W64
    (.bin .add .W64 (.bin .sub .W64 (.load 2 16 8) (.lit 1)) (.bin .mul .W64 (.bin .sub .W64 (.load 2 16 8) (.lit 1))
    (.lit 2))) (.lit 4))) 3 0).withAlias (.bin .add .W64 (.ptr 0 32) (.bin .mul .W64 (.reg .rax) (.lit 8))) 4
    0).withAlias (.bin .add .W64 (.bin .shl .W64 (.bin .add .W64 (.bin .sub .W64 (.load 2 16 8) (.lit 1)) (.bin .mul
    .W64 (.bin .sub .W64 (.load 2 16 8) (.lit 1)) (.lit 2))) (.lit 4)) (.load 2 8 8)) 5 0
/-- Walk `w835` from directive 835, `leaq 560(%rsp), %rax`. -/
def S835 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w850` from directive 850, `movq %rbx, %rdi`. -/
def S850 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w852` from directive 852, `movq %rax, %rbx`. -/
def S852 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w860` from directive 860, `movq %rax, %r15`. -/
def S860 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w872` from directive 872, `.LLeaf_prove_balance_bdf7219a_111:`. -/
def S872 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w891` from directive 891, `subq %r12, %rbx`. -/
def S891 : SState := (init [2400] [(.r13, .ptr 0 1848), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w898` from directive 898, `movq %r12, 1864(%rsp)`. -/
def S898 : SState := (init [2400] [(.r13, .ptr 0 1848), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w911` from directive 911, `.LLeaf_prove_balance_bdf7219a_115:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin
.mul .W64 (.reg .r13) (.lit 2))`, 2 at `.bin .add .W64 (.ptr 0 32) (.reg .r13)`. -/
def S911 : SState := (((init [2400, 104, 408] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.ptr 0
    32) (.bin .mul .W64 (.reg .r13) (.lit 2))) 1 0).withAlias (.bin .add .W64 (.ptr 0 32) (.reg .r13)) 2 0
/-- Walk `w924` from directive 924, `testq %rax, %rax`. -/
def S924 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w934` from directive 934, `cmpq $0, 384(%rsp,%r13)`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.reg
.r13)`. -/
def S934 : SState := ((init [2400, 408] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.ptr 0 32)
    (.reg .r13)) 1 0

end

end X86.Pilot.LeafBalanceW5
