module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_commit
public meta import X86.Code.F.Stack_open_commit
public meta import X86.Sym

/-!
# `stack_open::commit`: the walks

Walk `wI` starts at directive `I`, after a call (35, 48, 52, 55, 60, 70, 77) or at the join after `free` (81); each
ends at the next call, a `ud2` or the return. Region 0 is the stack: 232 bytes from 24 below the body's RSP (the
stack arguments of `commit_words`) to the return address's end. `w35` aliases the top level's header, `w70` the sums'
block, `w77` and `w81` the result.
-/

namespace X86.Pilot.SOCWalks

open X86.Sym X86.Code.F.Stack_open_commit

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
/-- Walk `w81` from directive 81, `.LStack_open_commit_9:`; regions 1 at `.reg .r15`. -/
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

/-- The call leaf of `w0`. -/
theorem w0_4 : (keeps w0.S4 [.r10, .r11] &&
    w0.S4.reg .rcx == some (.bin .shr .W64 (.reg .rcx) (.bin .add .W64 (.reg .r8) (.lit 18446744073709551610))) &&
    w0.S4.reg .rbx == some (.reg .r9) && w0.S4.reg .rdx == some (.reg .rcx) && w0.S4.reg .rsi == some (.reg .rdx) &&
    w0.S4.reg .rdi == some (.ptr 0 96) && w0.S4.reg .rsp == some (.ptr 0 0) && w0.S4.reg .r8 == some (.lit 64) &&
    w0.S4.reg .r9 == some (.bin .add .W64 (.reg .r9) (.bin .add .W64 (.reg .r8) (.lit 18446744073709551610))) &&
    w0.S4.reg .r12 == some (.reg .rsi) && w0.S4.reg .r13 == some (.reg .rcx) && w0.S4.reg .r14 == some (.reg .r8) &&
    w0.S4.reg .r15 == some (.reg .rdi) && loadSym w0.S4.mem 0 8 8 == .reg .r9 &&
    loadSym w0.S4.mem 0 16 8 == .lit 1 && loadSym w0.S4.mem 0 32 8 == .reg .rdx &&
    loadSym w0.S4.mem 0 176 8 == .reg .rbx && loadSym w0.S4.mem 0 184 8 == .reg .r12 &&
    loadSym w0.S4.mem 0 192 8 == .reg .r13 && loadSym w0.S4.mem 0 200 8 == .reg .r14 &&
    loadSym w0.S4.mem 0 208 8 == .reg .r15 && loadSym w0.S4.mem 0 216 8 == .reg .rbp &&
    writesWithin w0.S4 [(0, 0, 24), (0, 32, 40), (0, 176, 224)] && w0.S4.regions == [232] &&
    w0.S4.reg .rbp == some (.ptr 0 96)) = true := by
  decide +kernel

/-- The call leaf of `w35`. -/
theorem w35_2 : (keeps w35.S2 [.rbx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w35.S2.reg .rsi == some (.load 1 0 8) && w35.S2.reg .rdi == some (.ptr 0 64) &&
    w35.S2.reg .rbp == some (.ptr 0 64) && w35.S2.reg .rsp == some (.ptr 0 16) &&
    loadSym w35.S2.mem 0 16 8 == .retAddr && writesWithin w35.S2 [(0, 16, 24)] &&
    w35.S2.regions == [232, 16]) = true := by
  decide +kernel

theorem w48_ok : (keeps w48.S0 [.rax, .rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w48.S0.reg .rdx == some (.lit 2) && w48.S0.reg .rsi == some (.ptr 0 64) && w48.S0.reg .rdi == some (.reg .r12) &&
    w48.S0.reg .rbp == some (.ptr 0 64) && w48.S0.reg .rsp == some (.ptr 0 16) &&
    loadSym w48.S0.mem 0 16 8 == .retAddr && writesWithin w48.S0 [(0, 16, 24)] &&
    w48.S0.regions == [232]) = true := by
  decide +kernel

theorem w52_ok : (keeps w52.S0 [.rax, .rbx, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w52.S0.reg .rsi == some (.lit 15) && w52.S0.reg .rdi == some (.reg .r12) &&
    w52.S0.reg .rbp == some (.ptr 0 64) && w52.S0.reg .rsp == some (.ptr 0 16) &&
    loadSym w52.S0.mem 0 16 8 == .retAddr && writesWithin w52.S0 [(0, 16, 24)] &&
    w52.S0.regions == [232]) = true := by
  decide +kernel

theorem w55_ok : (keeps w55.S0 [.rax, .rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w55.S0.reg .rdx == some (.reg .r14) && w55.S0.reg .rsi == some (.reg .r12) &&
    w55.S0.reg .rdi == some (.ptr 0 40) && w55.S0.reg .rbp == some (.ptr 0 40) &&
    w55.S0.reg .rsp == some (.ptr 0 16) && loadSym w55.S0.mem 0 16 8 == .retAddr &&
    writesWithin w55.S0 [(0, 16, 24)] && w55.S0.regions == [232]) = true := by
  decide +kernel

theorem w60_ok : (keeps w60.S0 [.rbx, .r9, .r10, .r11, .r12, .r14, .r15] && w60.S0.reg .rax == some (.load 0 32 8) &&
    w60.S0.reg .rcx == some (.ptr 0 160) && w60.S0.reg .rdx == some (.load 0 56 8) &&
    w60.S0.reg .rsi == some (.load 0 48 8) && w60.S0.reg .rdi == some (.ptr 0 64) &&
    w60.S0.reg .rbp == some (.ptr 0 40) && w60.S0.reg .rsp == some (.ptr 0 16) && w60.S0.reg .r8 == some (.lit 1) &&
    w60.S0.reg .r13 == some (.ptr 0 64) && loadSym w60.S0.mem 0 16 8 == .retAddr &&
    loadSym w60.S0.mem 0 168 8 == .reg .r13 && loadSym w60.S0.mem 0 160 8 == .load 0 32 8 &&
    writesWithin w60.S0 [(0, 16, 24), (0, 160, 176)] && w60.S0.regions == [232]) = true := by
  decide +kernel

theorem w70_ok : (keeps w70.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w70.S0.reg .rbp == some (.ptr 0 40) && w70.S0.reg .rsp == some (.ptr 0 24) &&
    w70.S0.reg .r13 == some (.ptr 0 64) && w70.S0.mem == [] && w70.S0.regions == [232, 16] &&
    keeps w70.S1 [.rax, .rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w70.S1.reg .rdx == some (.load 1 8 8) && w70.S1.reg .rsi == some (.load 1 0 8) &&
    w70.S1.reg .rdi == some (.reg .r12) && w70.S1.reg .rbp == some (.ptr 0 40) &&
    w70.S1.reg .rsp == some (.ptr 0 16) && w70.S1.reg .r13 == some (.load 0 72 8) &&
    loadSym w70.S1.mem 0 16 8 == .retAddr && writesWithin w70.S1 [(0, 16, 24)] &&
    w70.S1.regions == [232, 16]) = true := by
  decide +kernel

theorem w77_ok : (keeps w77.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w77.S0.reg .rax == some (.load 0 56 8) && w77.S0.reg .rbx == some (.load 0 176 8) &&
    w77.S0.reg .rbp == some (.load 0 216 8) && w77.S0.reg .rsp == some (.ptr 0 232) &&
    w77.S0.reg .r12 == some (.load 0 184 8) && w77.S0.reg .r13 == some (.load 0 192 8) &&
    w77.S0.reg .r14 == some (.load 0 200 8) && w77.S0.reg .r15 == some (.load 0 208 8) &&
    loadSym w77.S0.mem 1 88 8 == .lit 0 && loadSym w77.S0.mem 1 104 8 == .reg .rbx &&
    loadSym w77.S0.mem 1 96 8 == .reg .r14 && loadSym w77.S0.mem 1 24 8 == .load 0 120 8 &&
    loadSym w77.S0.mem 1 16 8 == .load 0 112 8 && loadSym w77.S0.mem 1 8 8 == .load 0 104 8 &&
    loadSym w77.S0.mem 1 0 8 == .load 0 96 8 && loadSym w77.S0.mem 1 56 8 == .load 0 152 8 &&
    loadSym w77.S0.mem 1 48 8 == .load 0 144 8 && loadSym w77.S0.mem 1 40 8 == .load 0 136 8 &&
    loadSym w77.S0.mem 1 32 8 == .load 0 128 8 && loadSym w77.S0.mem 1 72 8 == .load 0 48 8 &&
    loadSym w77.S0.mem 1 64 8 == .load 0 40 8 && loadSym w77.S0.mem 1 80 8 == .load 0 56 8 &&
    writesWithin w77.S0 [(1, 0, 112)] && w77.S0.regions == [232, 112] &&
    keeps w77.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w77.S1.reg .rdi == some (.reg .r13) && w77.S1.reg .rbp == some (.ptr 0 40) &&
    w77.S1.reg .rsp == some (.ptr 0 16) && loadSym w77.S1.mem 0 16 8 == .retAddr &&
    writesWithin w77.S1 [(0, 16, 24)] && w77.S1.regions == [232, 112]) = true := by
  decide +kernel

theorem w81_ok : (keeps w81.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w81.S0.reg .rax == some (.load 0 56 8) && w81.S0.reg .rbx == some (.load 0 176 8) &&
    w81.S0.reg .rbp == some (.load 0 216 8) && w81.S0.reg .rsp == some (.ptr 0 232) &&
    w81.S0.reg .r12 == some (.load 0 184 8) && w81.S0.reg .r13 == some (.load 0 192 8) &&
    w81.S0.reg .r14 == some (.load 0 200 8) && w81.S0.reg .r15 == some (.load 0 208 8) &&
    loadSym w81.S0.mem 1 88 8 == .lit 0 && loadSym w81.S0.mem 1 104 8 == .reg .rbx &&
    loadSym w81.S0.mem 1 96 8 == .reg .r14 && loadSym w81.S0.mem 1 24 8 == .load 0 120 8 &&
    loadSym w81.S0.mem 1 16 8 == .load 0 112 8 && loadSym w81.S0.mem 1 8 8 == .load 0 104 8 &&
    loadSym w81.S0.mem 1 0 8 == .load 0 96 8 && loadSym w81.S0.mem 1 56 8 == .load 0 152 8 &&
    loadSym w81.S0.mem 1 48 8 == .load 0 144 8 && loadSym w81.S0.mem 1 40 8 == .load 0 136 8 &&
    loadSym w81.S0.mem 1 32 8 == .load 0 128 8 && loadSym w81.S0.mem 1 72 8 == .load 0 48 8 &&
    loadSym w81.S0.mem 1 64 8 == .load 0 40 8 && loadSym w81.S0.mem 1 80 8 == .load 0 56 8 &&
    writesWithin w81.S0 [(1, 0, 112)] && w81.S0.regions == [232, 112]) = true := by
  decide +kernel

end

end X86.Pilot.SOCWalks
