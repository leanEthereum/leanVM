module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_commit_c6308359
public meta import X86.Code.F.Stack_open_commit_c6308359
public meta import X86.Sym

/-!
# `stack_open::commit`: the walks

Walk `wI` starts at directive `I`, after a call (35, 48, 52, 55, 60, 70, 77) or at the join after `free` (81); each
ends at the next call, a `ud2` or the return. Region 0 is the stack: 232 bytes from 24 below the body's RSP (the
stack arguments of `commit_words`) to the return address's end. `w35` aliases the top level's header, `w70` the sums'
block, `w77` and `w81` the result.
-/

namespace X86.Pilot.SOCWalks

open X86.Sym X86.Code.F.Stack_open_commit_c6308359

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry. -/
def S0 : SState := init [232] [(.rsp, .ptr 0 224)]
/-- Walk `w35` from directive 35, `addq $16, %rsp`; regions 1 at `.bin .add .W64 (.load 0 128 8) (.bin .mul .W64
(.bin .add .W64 (.load 0 136 8) (.bin .mul .W64 (.load 0 136 8) (.lit 2))) (.lit 8))` -16. -/
def S35 : SState := (init [232, 16] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 96)]).withAlias (.bin .add .W64 (.load 0 128 8)
    (.bin .mul .W64 (.bin .add .W64 (.load 0 136 8) (.bin .mul .W64 (.load 0 136 8) (.lit 2))) (.lit 8))) 1 16
/-- Walk `w48` from directive 48, `movl $2, %edx`. -/
def S48 : SState := init [232] [(.rsp, .ptr 0 24), (.rbp, .ptr 0 64)]
/-- Walk `w52` from directive 52, `movq %r12, %rdi`. -/
def S52 : SState := init [232] [(.rsp, .ptr 0 24), (.rbp, .ptr 0 64)]
/-- Walk `w55` from directive 55, `leaq 16(%rsp), %rbp`. -/
def S55 : SState := init [232] [(.rsp, .ptr 0 24), (.rbp, .ptr 0 64)]
/-- Walk `w60` from directive 60, `movq 8(%rbp), %rsi`. -/
def S60 : SState := init [232] [(.rsp, .ptr 0 24), (.rbp, .ptr 0 40)]
/-- Walk `w70` from directive 70, `cmpq $0, 16(%r13)`; regions 1 at `.load 0 72 8`. -/
def S70 : SState := (init [232, 16] [(.r13, .ptr 0 64), (.rsp, .ptr 0 24), (.rbp, .ptr 0 40)]).withAlias (.load 0 72
    8) 1 0
/-- Walk `w77` from directive 77, `cmpq $0, 40(%rsp)`; regions 1 at `.reg .r15`. -/
def S77 : SState := (init [232, 112] [(.rsp, .ptr 0 24), (.rbp, .ptr 0 40)]).withAlias (.reg .r15) 1 0
/-- Walk `w81` from directive 81, `.LStack_open_commit_c6308359_9:`; regions 1 at `.reg .r15`. -/
def S81 : SState := (init [232, 112] [(.rsp, .ptr 0 24), (.rbp, .ptr 0 40)]).withAlias (.reg .r15) 1 0

sym_walk w0 := run code jumps [] 0 S0
sym_walk w35 := run code jumps [] 35 S35
sym_walk w48 := run code jumps [] 48 S48
sym_walk w52 := run code jumps [] 52 S52
sym_walk w55 := run code jumps [] 55 S55
sym_walk w60 := run code jumps [] 60 S60
sym_walk w70 := run code jumps [] 70 S70
sym_walk w77 := run code jumps [] 77 S77
sym_walk w81 := run code jumps [] 81 S81

end

end X86.Pilot.SOCWalks
