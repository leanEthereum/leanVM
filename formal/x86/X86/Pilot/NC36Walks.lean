module

public import X86.Spec.Kit
public import X86.Code.F.New_call_260288c3
public meta import X86.Code.F.New_call_260288c3
public meta import X86.Sym

/-!
# The walks of `New_call_36`, the pool task of `initial_basis`' claim blocks

Drafted by `scripts/walkgen.py New_call_36 --cuts 53` (the backward scan cut before its element read, which it may
not own at count 0; that element's region 16 bytes). Region 0 is the frame: 88 bytes up to the return address's end,
the callee's return slot at 0, `eq_part`'s result at 8, the pushes from 32. `w0` the entry, `w18` the claim head to
`eq_part`, `w29` after it, `w37` the forward scan for the first nonzero entry, `w50` the backward scan's test (count 0:
the store), `w53` its element (nonzero: the store).
-/

namespace X86.Pilot.NC36Walks

open X86.Sym X86.Code.F.New_call_260288c3

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .rdi`. -/
def S0 : SState := (init [88, 40] [(.rsp, .ptr 0 80)]).withAlias (.reg .rdi) 1 0
/-- Walk `w18` from directive 18, `.LNew_call_260288c3_2:`; regions 1 at `.bin .add .W64 (.reg .r13) (.bin .mul .W64
(.reg .r14) (.lit 8))`, 2 at `.reg .r15`, 3 at `.load 1 0 8`. -/
def S18 : SState := (((init [88, 8, 8, 32] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .r13) (.bin .mul .W64
    (.reg .r14) (.lit 8))) 1 0).withAlias (.reg .r15) 2 0).withAlias (.load 1 0 8) 3 0
/-- Walk `w29` from directive 29, `movq 8(%rsp), %rdi`. -/
def S29 : SState := init [88] [(.rsp, .ptr 0 8)]
/-- Walk `w37` from directive 37, `.LNew_call_260288c3_5:`; regions 1 at `.reg .rdi`. -/
def S37 : SState := (init [88, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rdi) 1 0
/-- Walk `w50` from directive 50, `.LNew_call_260288c3_9:`; regions 1 at `.bin .add .W64 (.reg .r12) (.bin .mul .W64
(.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 4))) (.lit 8))`. -/
def S50 : SState := (init [88, 40] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.bin
    .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 4))) (.lit 8))) 1 0
/-- Walk `w53` from directive 53, `movq %rsi, %r8`; regions 1 at `.reg .rdx` -16, 2 at `.bin .add .W64 (.reg .r12)
(.bin .mul .W64 (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 4))) (.lit 8))`. -/
def S53 : SState := ((init [88, 16, 40] [(.rsp, .ptr 0 8)]).withAlias (.reg .rdx) 1 16).withAlias (.bin .add .W64
    (.reg .r12) (.bin .mul .W64 (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 4))) (.lit 8))) 2 0

sym_walk w0 := run code jumps [18, 37, 50, 53] 0 S0
sym_walk w18 := run code jumps [18, 37, 50, 53] 18 S18
sym_walk w29 := run code jumps [18, 37, 50, 53] 29 S29
sym_walk w37 := run code jumps [18, 37, 50, 53] 37 S37
sym_walk w50 := run code jumps [18, 37, 50, 53] 50 S50
sym_walk w53 := run code jumps [18, 37, 50, 53] 53 S53

theorem w0_ok : (csOk w0.S0 && keeps w0.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w0.S0.reg .rsp == some (.ptr 0 88) && loadSym w0.S0.mem 0 32 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 40 8 == .reg .r12 && loadSym w0.S0.mem 0 48 8 == .reg .r13 &&
    loadSym w0.S0.mem 0 56 8 == .reg .r14 && loadSym w0.S0.mem 0 64 8 == .reg .r15 &&
    loadSym w0.S0.mem 0 72 8 == .reg .rbp && writesWithin w0.S0 [(0, 32, 80)] && w0.S0.regions == [88, 40] &&
    keeps w0.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w0.S1.reg .rbx == some (.reg .rdx) &&
w0.S1.reg .rbp == some (.ite (.or (.cmp .ult .W64 (.load 1 16 8) (.reg .rsi)) (.cmp .eq .W64 (.load 1 16 8) (.reg
      .rsi))) (.reg .rsi) (.load 1 16 8)) && w0.S1.reg .rsp == some (.ptr 0 8) &&
    w0.S1.reg .r12 == some (.load 1 32 8) && w0.S1.reg .r13 == some (.load 1 8 8) &&
    w0.S1.reg .r14 == some (.reg .rsi) && w0.S1.reg .r15 == some (.load 1 24 8) &&
    loadSym w0.S1.mem 0 32 8 == .reg .rbx && loadSym w0.S1.mem 0 40 8 == .reg .r12 &&
    loadSym w0.S1.mem 0 48 8 == .reg .r13 && loadSym w0.S1.mem 0 56 8 == .reg .r14 &&
    loadSym w0.S1.mem 0 64 8 == .reg .r15 && loadSym w0.S1.mem 0 72 8 == .reg .rbp &&
    writesWithin w0.S1 [(0, 32, 80)] && w0.S1.regions == [88, 40]) = true := by
  decide +kernel

theorem w18_ok : (csOk w18.S0 && keeps w18.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w18.S0.reg .rsp == some (.ptr 0 8) && w18.S0.mem == [] && w18.S0.regions == [88, 8, 8, 32] && csOk w18.S1 &&
    keeps w18.S1 [.r10, .r11] && w18.S1.reg .rax == some (.load 1 0 8) && w18.S1.reg .rcx == some (.load 3 24 8) &&
    w18.S1.reg .rdx == some (.load 3 16 8) && w18.S1.reg .rsi == some (.load 3 8 8) &&
    w18.S1.reg .rdi == some (.ptr 0 8) && w18.S1.reg .rsp == some (.ptr 0 0) && w18.S1.reg .r8 == some (.lit 6) &&
    w18.S1.reg .r9 == some (.load 2 0 8) && loadSym w18.S1.mem 0 0 8 == .retAddr &&
    writesWithin w18.S1 [(0, 0, 8)] && w18.S1.regions == [88, 8, 8, 32]) = true := by
  decide +kernel

theorem w29_ok : (csOk w29.S0 && keeps w29.S0 [.r8, .r9, .r10, .r11] &&
    w29.S0.reg .rax == some (.un .neg .W64 (.bin .shl .W64 (.load 0 24 8) (.lit 4))) &&
    w29.S0.reg .rcx == some (.lit 0) &&
    w29.S0.reg .rdx == some (.bin .add .W64 (.load 0 16 8) (.bin .shl .W64 (.load 0 24 8) (.lit 4))) &&
    w29.S0.reg .rsi == some (.load 0 24 8) && w29.S0.reg .rdi == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    w29.S0.reg .rsp == some (.ptr 0 8) && w29.S0.mem == [] && w29.S0.regions == [88] && csOk w29.S1 &&
    keeps w29.S1 [.r8, .r9, .r10, .r11] && w29.S1.reg .rax == some (.bin .shl .W64 (.load 0 24 8) (.lit 4)) &&
    w29.S1.reg .rcx == some (.lit 0) &&
    w29.S1.reg .rdx == some (.bin .add .W64 (.load 0 16 8) (.bin .shl .W64 (.load 0 24 8) (.lit 4))) &&
    w29.S1.reg .rsi == some (.load 0 24 8) && w29.S1.reg .rdi == some (.load 0 16 8) &&
    w29.S1.reg .rsp == some (.ptr 0 8) && w29.S1.mem == [] && w29.S1.regions == [88]) = true := by
  decide +kernel

theorem w37_ok : (csOk w37.S0 && keeps w37.S0 [.rcx, .rdx, .rsi, .r9, .r10, .r11] &&
    w37.S0.reg .rax == some (.un .neg .W64 (.reg .rax)) &&
    w37.S0.reg .rdi == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w37.S0.reg .rsp == some (.ptr 0 8) &&
    w37.S0.reg .r8 == some (.bin .or .W64 (.load 1 8 8) (.load 1 0 8)) && w37.S0.mem == [] &&
    w37.S0.regions == [88, 16] && csOk w37.S1 && keeps w37.S1 [.rax, .rdx, .rsi, .r9, .r10, .r11] &&
    w37.S1.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) &&
    w37.S1.reg .rdi == some (.bin .add .W64 (.lit 16) (.reg .rdi)) && w37.S1.reg .rsp == some (.ptr 0 8) &&
    w37.S1.reg .r8 == some (.bin .or .W64 (.load 1 8 8) (.load 1 0 8)) && w37.S1.mem == [] &&
    w37.S1.regions == [88, 16] && csOk w37.S2 && keeps w37.S2 [.rdx, .rsi, .r9, .r10, .r11] &&
    w37.S2.reg .rax == some (.un .neg .W64 (.reg .rax)) && w37.S2.reg .rcx == some (.lit 0) &&
    w37.S2.reg .rdi == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w37.S2.reg .rsp == some (.ptr 0 8) &&
    w37.S2.reg .r8 == some (.bin .or .W64 (.load 1 8 8) (.load 1 0 8)) && w37.S2.mem == [] &&
    w37.S2.regions == [88, 16]) = true := by
  decide +kernel

theorem w50_ok : (keeps w50.S0 [.rbx, .rcx, .rsi, .rdi, .rbp, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w50.S0.reg .rax == some (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 4))) &&
    w50.S0.reg .rdx == some (.load 0 24 8) && w50.S0.reg .rsp == some (.ptr 0 8) &&
    w50.S0.reg .r8 == some (.lit 0) && w50.S0.reg .r14 == some (.reg .rdi) && loadSym w50.S0.mem 1 32 8 == .lit 0 &&
    loadSym w50.S0.mem 1 24 8 == .reg .rcx && loadSym w50.S0.mem 1 8 8 == .load 0 16 8 &&
    loadSym w50.S0.mem 1 0 8 == .load 0 8 8 && loadSym w50.S0.mem 1 16 8 == .load 0 24 8 &&
    writesWithin w50.S0 [(1, 0, 40)] && w50.S0.regions == [88, 40] &&
    keeps w50.S1 [.rcx, .rsi, .rdi, .r9, .r10, .r11] &&
    w50.S1.reg .rax == some (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 4))) &&
    w50.S1.reg .rbx == some (.load 0 32 8) && w50.S1.reg .rdx == some (.load 0 24 8) &&
    w50.S1.reg .rbp == some (.load 0 72 8) && w50.S1.reg .rsp == some (.ptr 0 88) &&
    w50.S1.reg .r8 == some (.lit 0) && w50.S1.reg .r12 == some (.load 0 40 8) &&
    w50.S1.reg .r13 == some (.load 0 48 8) && w50.S1.reg .r14 == some (.load 0 56 8) &&
    w50.S1.reg .r15 == some (.load 0 64 8) && loadSym w50.S1.mem 1 32 8 == .lit 0 &&
    loadSym w50.S1.mem 1 24 8 == .reg .rcx && loadSym w50.S1.mem 1 8 8 == .load 0 16 8 &&
    loadSym w50.S1.mem 1 0 8 == .load 0 8 8 && loadSym w50.S1.mem 1 16 8 == .load 0 24 8 &&
    writesWithin w50.S1 [(1, 0, 40)] && w50.S1.regions == [88, 40] && csOk w50.S2 &&
    keeps w50.S2 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w50.S2.reg .rsp == some (.ptr 0 8) &&
    w50.S2.mem == [] && w50.S2.regions == [88, 40]) = true := by
  decide +kernel

theorem w53_ok : (csOk w53.S0 && keeps w53.S0 [.rcx, .rdi, .r9, .r10, .r11] &&
    w53.S0.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) &&
    w53.S0.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 18446744073709551600)) &&
    w53.S0.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 18446744073709551615)) &&
    w53.S0.reg .rsp == some (.ptr 0 8) && w53.S0.reg .r8 == some (.reg .rsi) && w53.S0.mem == [] &&
    w53.S0.regions == [88, 16, 40] && keeps w53.S1 [.rbx, .rcx, .rdi, .rbp, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w53.S1.reg .rax == some (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 4))) &&
    w53.S1.reg .rdx == some (.load 0 24 8) &&
    w53.S1.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 18446744073709551615)) &&
    w53.S1.reg .rsp == some (.ptr 0 8) && w53.S1.reg .r8 == some (.reg .rsi) &&
    w53.S1.reg .r14 == some (.reg .rdi) && loadSym w53.S1.mem 2 32 8 == .reg .rsi &&
    loadSym w53.S1.mem 2 24 8 == .reg .rcx && loadSym w53.S1.mem 2 8 8 == .load 0 16 8 &&
    loadSym w53.S1.mem 2 0 8 == .load 0 8 8 && loadSym w53.S1.mem 2 16 8 == .load 0 24 8 &&
    writesWithin w53.S1 [(2, 0, 40)] && w53.S1.regions == [88, 16, 40] &&
    keeps w53.S2 [.rcx, .rdi, .r9, .r10, .r11] &&
    w53.S2.reg .rax == some (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 4))) &&
    w53.S2.reg .rbx == some (.load 0 32 8) && w53.S2.reg .rdx == some (.load 0 24 8) &&
    w53.S2.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 18446744073709551615)) &&
    w53.S2.reg .rbp == some (.load 0 72 8) && w53.S2.reg .rsp == some (.ptr 0 88) &&
    w53.S2.reg .r8 == some (.reg .rsi) && w53.S2.reg .r12 == some (.load 0 40 8) &&
    w53.S2.reg .r13 == some (.load 0 48 8) && w53.S2.reg .r14 == some (.load 0 56 8) &&
    w53.S2.reg .r15 == some (.load 0 64 8) && loadSym w53.S2.mem 2 32 8 == .reg .rsi &&
    loadSym w53.S2.mem 2 24 8 == .reg .rcx && loadSym w53.S2.mem 2 8 8 == .load 0 16 8 &&
    loadSym w53.S2.mem 2 0 8 == .load 0 8 8 && loadSym w53.S2.mem 2 16 8 == .load 0 24 8 &&
    writesWithin w53.S2 [(2, 0, 40)] && w53.S2.regions == [88, 16, 40]) = true := by
  decide +kernel

end

end X86.Pilot.NC36Walks
