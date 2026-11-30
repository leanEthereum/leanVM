module

public import X86.Spec.Kit
public import X86.Code.F.Plan_44ada0a6
public meta import X86.Code.F.Plan_44ada0a6
public meta import X86.Sym

/-!
# The walks of `Plan`, drafted by walkgen, kept as written

Written by `scripts/walkgen.py Plan`: a draft for a pilot's walks module. Walk `wI` starts at directive `I`; the cuts
are the loop heads, the divisions, the frame's restores and joins. Region 0 is the stack: 320 bytes up to the return
address's end, RSP at its offset in each walk. Further regions are the aliases each walk's accesses need.
-/

namespace X86.Pilot.PBWalks

open X86.Sym X86.Code.F.Plan_44ada0a6

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry. -/
def S0 : SState := (init [320] [(.rsp, .ptr 0 312)]).withAlign 0 4
/-- Walk `w19` from directive 19, `movq 16(%r15), %r15`. -/
def S19 : SState := (init [320] [(.r15, .ptr 0 240), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w37` from directive 37, `movq %r15, %rcx`. -/
def S37 : SState := (init [320] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w51` from directive 51, `.LPlan_44ada0a6_7:`; regions 1 at `.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg
.rcx) (.lit 8))`, 2 at `.bin .add .W64 (.reg .rbp) (.bin .shl .W64 (.load 1 0 8) (.lit 6))`, 3 at `.reg .rax`. -/
def S51 : SState := ((((init [320, 8, 64, 64] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg
    .rbx) (.bin .mul .W64 (.reg .rcx) (.lit 8))) 1 0).withAlias (.bin .add .W64 (.reg .rbp) (.bin .shl .W64 (.load 1 0
    8) (.lit 6))) 2 0).withAlias (.reg .rax) 3 0
/-- Walk `w67` from directive 67, `.LPlan_44ada0a6_9:`. -/
def S67 : SState := (init [320] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w84` from directive 84, `.LPlan_44ada0a6_30:`; regions 1 at `.bin .add .W64 (.reg .r13) (.reg .rbx)` -8. -/
def S84 : SState := ((init [320, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .r13) (.reg
    .rbx)) 1 8
/-- Walk `w102` from directive 102, `.LPlan_44ada0a6_35:`. -/
def S102 : SState := (init [320] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w117` from directive 117, `cmpq $-1, %rax`. -/
def S117 : SState := (init [320] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w130` from directive 130, `xorl %ebp, %ebp`. -/
def S130 : SState := (init [320] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w140` from directive 140, `movq 8(%r13), %rdi`. -/
def S140 : SState := (init [320] [(.r13, .ptr 0 40), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w152` from directive 152, `.LPlan_44ada0a6_13:`; regions 1 at `.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg
.rbp) (.lit 8))`, 2 at `.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.load 1 0 8) (.lit 8))`, 3 at `.bin .add
.W64 (.reg .r15) (.bin .shl .W64 (.load 1 0 8) (.lit 6))`, 4 at `.bin .add .W64 (.reg .rax) (.reg .r13)`. -/
def S152 : SState := (((((init [320, 8, 8, 64, 64] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg
    .rdi) (.bin .mul .W64 (.reg .rbp) (.lit 8))) 1 0).withAlias (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.load 1 0
    8) (.lit 8))) 2 0).withAlias (.bin .add .W64 (.reg .r15) (.bin .shl .W64 (.load 1 0 8) (.lit 6))) 3 0).withAlias
    (.bin .add .W64 (.reg .rax) (.reg .r13)) 4 0
/-- Walk `w170` from directive 170, `movq %r15, %rdx`; regions 1 at `.bin .add .W64 (.load 0 96 8) (.reg .r13)`. -/
def S170 : SState := ((init [320, 64] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.load 0 96 8)
    (.reg .r13)) 1 0
/-- Walk `w184` from directive 184, `.LPlan_44ada0a6_18:`. -/
def S184 : SState := (init [320] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w189` from directive 189, `.LPlan_44ada0a6_20:`. -/
def S189 : SState := (init [320] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w204` from directive 204, `.LPlan_44ada0a6_22:`; regions 1 at `.bin .add .W64 (.reg .rbx) (.reg .r12)`, 2 at
`.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r12) (.lit 8))`, 3 at `.bin .add .W64 (.reg .rax) (.bin
.shl .W64 (.reg .r13) (.lit 6))`. -/
def S204 : SState := ((((init [320, 8, 64, 64] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg
    .rbx) (.reg .r12)) 1 0).withAlias (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r12) (.lit 8))) 2
    0).withAlias (.bin .add .W64 (.reg .rax) (.bin .shl .W64 (.reg .r13) (.lit 6))) 3 0
/-- Walk `w219` from directive 219, `movq 32(%rsp), %rax`; regions 1 at `.bin .add .W64 (.load 0 48 8) (.bin .shl
.W64 (.reg .r13) (.lit 6))`. -/
def S219 : SState := ((init [320, 64] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.load 0 48 8)
    (.bin .shl .W64 (.reg .r13) (.lit 6))) 1 0
/-- Walk `w233` from directive 233, `.LPlan_44ada0a6_27:`; regions 1 at `.load 0 232 8`. -/
def S233 : SState := ((init [320, 96] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 232 8) 1 0

sym_walk w0 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 0 S0
sym_walk w19 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 19 S19
sym_walk w37 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 37 S37
sym_walk w51 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 51 S51
sym_walk w67 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 67 S67
sym_walk w84 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 84 S84
sym_walk w102 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 102 S102
sym_walk w117 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 117 S117
sym_walk w130 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 130 S130
sym_walk w140 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 140 S140
sym_walk w152 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 152 S152
sym_walk w170 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 170 S170
sym_walk w184 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 184 S184
sym_walk w189 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 189 S189
sym_walk w204 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 204 S204
sym_walk w219 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 219 S219
sym_walk w233 := run code jumps [51, 67, 84, 152, 184, 189, 204, 233] 233 S233

end

end X86.Pilot.PBWalks
