module

public import X86.Spec.Kit
public import X86.Code.F.Put
public meta import X86.Code.F.Put
public meta import X86.Sym

/-!
# `Mem::put`: the walks

Written by `scripts/walkgen.py Put`: a draft for a pilot's walks module. Walk `wI` starts at directive `I`; the cuts
are the loop heads, the divisions, the frame's restores and joins. Region 0 is the stack: 120 bytes up to the return
address's end, RSP at its offset in each walk. Further regions are the aliases each walk's accesses need.
-/

namespace X86.Pilot.PutWalks

open X86.Sym X86.Code.F.Put

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry. -/
def S0 : SState := init [120] [(.rsp, .ptr 0 112)]
/-- Walk `w19` from directive 19, `cmpb $1, (%r12)`. -/
def S19 : SState := init [120] [(.r12, .ptr 0 16), (.rsp, .ptr 0 8)]
/-- Walk `w28` from directive 28, `testq %rax, %rax`; regions 1 at `.reg .rax`. -/
def S28 : SState := (init [120, 4] [(.r12, .ptr 0 16), (.rsp, .ptr 0 8)]).withAlias (.reg .rax) 1 0
/-- Walk `w36` from directive 36, `.LPut_8:`; regions 1 at `.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbp)
(.lit 4))` -4, 2 at `.reg .r15`. -/
def S36 : SState := ((init [120, 8, 48] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .rbx) (.bin .mul .W64
    (.reg .rbp) (.lit 4))) 1 4).withAlias (.reg .r15) 2 0
/-- Walk `w44` from directive 44, `testb $1, %al`; regions 1 at `.reg .r15`, 2 at `.bin .add .W64 (.load 1 64 8)
(.bin .mul .W64 (.un .trunc .W32 (.reg .rdx)) (.lit 8))`. -/
def S44 : SState := ((init [120, 80, 8] [(.rsp, .ptr 0 8)]).withAlias (.reg .r15) 1 0).withAlias (.bin .add .W64
    (.load 1 64 8) (.bin .mul .W64 (.un .trunc .W32 (.reg .rdx)) (.lit 8))) 2 0
/-- Walk `w56` from directive 56, `.LPut_11:`; regions 1 at `.reg .r15`, 2 at `.bin .add .W64 (.load 1 88 8) (.bin
.mul .W64 (.un .trunc .W32 (.reg .r12)) (.lit 8))`. -/
def S56 : SState := ((init [120, 104, 8] [(.rsp, .ptr 0 8)]).withAlias (.reg .r15) 1 0).withAlias (.bin .add .W64
    (.load 1 88 8) (.bin .mul .W64 (.un .trunc .W32 (.reg .r12)) (.lit 8))) 2 0
/-- Walk `w69` from directive 69, `cmpb $1, 40(%rsp)`; regions 1 at `.bin .add .W64 (.reg .rbx) (.bin .mul .W64
(.reg .rbp) (.lit 4))`. -/
def S69 : SState := (init [120, 4] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg
    .rbp) (.lit 4))) 1 0
/-- Walk `w77` from directive 77, `movq 16(%rsp), %rbx`; regions 1 at `.bin .add .W64 (.load 0 24 8) (.bin .mul
.W64 (.reg .rbp) (.lit 4))`. -/
def S77 : SState := (init [120, 4] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.load 0 24 8) (.bin .mul .W64 (.reg
    .rbp) (.lit 4))) 1 0
/-- Walk `w92` from directive 92, `.LPut_4:`. -/
def S92 : SState := init [120] [(.rsp, .ptr 0 8)]
/-- Walk `w101` from directive 101, `.LPut_2:`. -/
def S101 : SState := init [120] [(.rsp, .ptr 0 8)]

sym_walk w0 := run code jumps [36, 56] 0 S0
sym_walk w19 := run code jumps [36, 56] 19 S19
sym_walk w28 := run code jumps [36, 56] 28 S28
sym_walk w36 := run code jumps [36, 56] 36 S36
sym_walk w44 := run code jumps [36, 56] 44 S44
sym_walk w56 := run code jumps [36, 56] 56 S56
sym_walk w69 := run code jumps [36, 56] 69 S69
sym_walk w77 := run code jumps [36, 56] 77 S77
sym_walk w92 := run code jumps [36, 56] 92 S92
sym_walk w101 := run code jumps [36, 56] 101 S101

theorem w0_ok : (keeps w0.S0 [.rax, .rbx, .r9, .r10, .r11, .r13] && w0.S0.reg .rcx == some (.reg .rdx) &&
    w0.S0.reg .rdx == some (.un .trunc .W32 (.reg .rsi)) && w0.S0.reg .rsi == some (.reg .rdi) &&
    w0.S0.reg .rdi == some (.ptr 0 16) && w0.S0.reg .rbp == some (.un .trunc .W32 (.reg .rsi)) &&
    w0.S0.reg .rsp == some (.ptr 0 0) && w0.S0.reg .r8 == some (.reg .rcx) && w0.S0.reg .r12 == some (.ptr 0 16) &&
    w0.S0.reg .r14 == some (.reg .rdx) && w0.S0.reg .r15 == some (.reg .rdi) &&
    loadSym w0.S0.mem 0 0 8 == .retAddr && loadSym w0.S0.mem 0 40 8 == .reg .rcx &&
    loadSym w0.S0.mem 0 64 8 == .reg .rbx && loadSym w0.S0.mem 0 72 8 == .reg .r12 &&
    loadSym w0.S0.mem 0 80 8 == .reg .r13 && loadSym w0.S0.mem 0 88 8 == .reg .r14 &&
    loadSym w0.S0.mem 0 96 8 == .reg .r15 && loadSym w0.S0.mem 0 104 8 == .reg .rbp &&
    writesWithin w0.S0 [(0, 0, 8), (0, 40, 48), (0, 64, 112)] && w0.S0.regions == [120]) = true := by
  decide +kernel

theorem w19_ok : (keeps w19.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w19.S0.reg .rax == some (.lit 0) &&
    w19.S0.reg .rbx == some (.load 0 64 8) && w19.S0.reg .rbp == some (.load 0 104 8) &&
    w19.S0.reg .rsp == some (.ptr 0 120) && w19.S0.reg .r12 == some (.load 0 72 8) &&
    w19.S0.reg .r13 == some (.load 0 80 8) && w19.S0.reg .r14 == some (.load 0 88 8) &&
    w19.S0.reg .r15 == some (.load 0 96 8) && w19.S0.mem == [] && w19.S0.regions == [120] &&
    keeps w19.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w19.S1.reg .rdi == some (.lit 4) && w19.S1.reg .rsp == some (.ptr 0 0) && w19.S1.reg .r12 == some (.ptr 0 16) &&
    loadSym w19.S1.mem 0 0 8 == .retAddr && writesWithin w19.S1 [(0, 0, 8)] && w19.S1.regions == [120] &&
    keeps w19.S2 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w19.S2.reg .rax == some (.load 0 24 8) &&
    w19.S2.reg .rbx == some (.load 0 64 8) && w19.S2.reg .rbp == some (.load 0 104 8) &&
    w19.S2.reg .rsp == some (.ptr 0 120) && w19.S2.reg .r12 == some (.load 0 72 8) &&
    w19.S2.reg .r13 == some (.load 0 80 8) && w19.S2.reg .r14 == some (.load 0 88 8) &&
    w19.S2.reg .r15 == some (.load 0 96 8) && w19.S2.mem == [] && w19.S2.regions == [120]) = true := by
  decide +kernel

theorem w28_ok : (keeps w28.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w28.S0.reg .rsp == some (.ptr 0 8) && w28.S0.reg .r12 == some (.ptr 0 16) && w28.S0.mem == [] &&
    w28.S0.regions == [120, 4] && keeps w28.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w28.S1.reg .rax == some (.ptr 0 16) && w28.S1.reg .rbx == some (.reg .rax) && w28.S1.reg .rbp == some (.lit 1) &&
    w28.S1.reg .rsp == some (.ptr 0 8) && w28.S1.reg .r12 == some (.ptr 0 16) &&
    loadSym w28.S1.mem 0 24 8 == .reg .rax && loadSym w28.S1.mem 0 16 8 == .lit 1 &&
    loadSym w28.S1.mem 1 0 4 == .un .trunc .W32 (.reg .rbp) && writesWithin w28.S1 [(0, 16, 32), (1, 0, 4)] &&
    w28.S1.regions == [120, 4]) = true := by
  decide +kernel

theorem w36_ok : (keeps w36.S0 [.rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w36.S0.reg .rax == some (.reg .rbp) && w36.S0.reg .rdx == some (.load 1 0 4) &&
    w36.S0.reg .rsi == some (.load 2 40 8) && w36.S0.reg .rdi == some (.load 2 32 8) &&
    w36.S0.reg .rbp == some (.bin .sub .W64 (.reg .rbp) (.lit 1)) && w36.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym w36.S0.mem 0 0 8 == .retAddr && loadSym w36.S0.mem 0 32 8 == .bin .sub .W64 (.reg .rbp) (.lit 1) &&
    writesWithin w36.S0 [(0, 0, 8), (0, 32, 40)] && w36.S0.regions == [120, 8, 48]) = true := by
  decide +kernel

theorem w44_ok : (csOk w44.S0 && keeps w44.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w44.S0.reg .rsp == some (.ptr 0 8) && w44.S0.mem == [] && w44.S0.regions == [120, 80, 8] &&
    keeps w44.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w44.S1.reg .rax == some (.lit 0) &&
    w44.S1.reg .rbx == some (.load 0 64 8) && w44.S1.reg .rbp == some (.load 0 104 8) &&
    w44.S1.reg .rsp == some (.ptr 0 120) && w44.S1.reg .r12 == some (.load 0 72 8) &&
    w44.S1.reg .r13 == some (.load 0 80 8) && w44.S1.reg .r14 == some (.load 0 88 8) &&
    w44.S1.reg .r15 == some (.load 0 96 8) && w44.S1.mem == [] && w44.S1.regions == [120, 80, 8] && csOk w44.S2 &&
    keeps w44.S2 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w44.S2.reg .rdi == some (.load 0 24 8) &&
    w44.S2.reg .rsp == some (.ptr 0 0) && loadSym w44.S2.mem 0 0 8 == .retAddr && writesWithin w44.S2 [(0, 0, 8)] &&
    w44.S2.regions == [120, 80, 8] && csOk w44.S3 && keeps w44.S3 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w44.S3.reg .rax == some (.un .trunc .W32 (.reg .rdx)) && w44.S3.reg .rsp == some (.ptr 0 8) &&
    w44.S3.mem == [] && w44.S3.regions == [120, 80, 8] &&
    keeps w44.S4 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w44.S4.reg .rax == some (.un .trunc .W32 (.reg .rdx)) && w44.S4.reg .rcx == some (.load 1 64 8) &&
    w44.S4.reg .rdx == some (.lit 4294967295) && w44.S4.reg .rsp == some (.ptr 0 8) &&
    w44.S4.reg .r12 == some (.load 2 0 4) && loadSym w44.S4.mem 2 4 4 == .lit 4294967295 &&
    loadSym w44.S4.mem 2 0 4 == .lit 4294967295 && writesWithin w44.S4 [(2, 0, 8)] &&
    w44.S4.regions == [120, 80, 8] && keeps w44.S5 [.rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w44.S5.reg .rax == some (.lit 0) && w44.S5.reg .rbx == some (.load 0 64 8) &&
    w44.S5.reg .rcx == some (.load 1 64 8) && w44.S5.reg .rdx == some (.lit 4294967295) &&
    w44.S5.reg .rbp == some (.load 0 104 8) && w44.S5.reg .rsp == some (.ptr 0 120) &&
    w44.S5.reg .r12 == some (.load 0 72 8) && w44.S5.reg .r13 == some (.load 0 80 8) &&
    w44.S5.reg .r14 == some (.load 0 88 8) && w44.S5.reg .r15 == some (.load 0 96 8) &&
    loadSym w44.S5.mem 2 4 4 == .lit 4294967295 && loadSym w44.S5.mem 2 0 4 == .lit 4294967295 &&
    writesWithin w44.S5 [(2, 0, 8)] && w44.S5.regions == [120, 80, 8] &&
    keeps w44.S6 [.rbx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w44.S6.reg .rax == some (.un .trunc .W32 (.reg .rdx)) && w44.S6.reg .rcx == some (.load 1 64 8) &&
    w44.S6.reg .rdx == some (.lit 4294967295) && w44.S6.reg .rdi == some (.load 0 24 8) &&
    w44.S6.reg .rsp == some (.ptr 0 0) && w44.S6.reg .r12 == some (.load 2 0 4) &&
    loadSym w44.S6.mem 0 0 8 == .retAddr && loadSym w44.S6.mem 2 4 4 == .lit 4294967295 &&
    loadSym w44.S6.mem 2 0 4 == .lit 4294967295 && writesWithin w44.S6 [(0, 0, 8), (2, 0, 8)] &&
    w44.S6.regions == [120, 80, 8] &&
    keeps w44.S7 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w44.S7.reg .rax == some (.un .trunc .W32 (.reg .rdx)) && w44.S7.reg .rcx == some (.load 1 64 8) &&
    w44.S7.reg .rdx == some (.lit 4294967295) && w44.S7.reg .rsp == some (.ptr 0 8) &&
    w44.S7.reg .r12 == some (.load 2 0 4) && loadSym w44.S7.mem 2 4 4 == .lit 4294967295 &&
    loadSym w44.S7.mem 2 0 4 == .lit 4294967295 && writesWithin w44.S7 [(2, 0, 8)] &&
    w44.S7.regions == [120, 80, 8]) = true := by
  decide +kernel

theorem w56_ok : (csOk w56.S0 && keeps w56.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w56.S0.reg .rax == some (.un .trunc .W32 (.reg .r12)) && w56.S0.reg .rsp == some (.ptr 0 8) &&
    w56.S0.mem == [] && w56.S0.regions == [120, 104, 8] && keeps w56.S1 [.rbx, .rbp, .r9, .r10, .r11, .r14, .r15] &&
    w56.S1.reg .rax == some (.un .trunc .W32 (.reg .r12)) && w56.S1.reg .rcx == some (.reg .r14) &&
    w56.S1.reg .rdx == some (.load 2 0 4) && w56.S1.reg .rsi == some (.reg .r15) &&
    w56.S1.reg .rdi == some (.ptr 0 48) && w56.S1.reg .rsp == some (.ptr 0 0) &&
    w56.S1.reg .r8 == some (.load 0 40 8) && w56.S1.reg .r12 == some (.load 2 4 4) &&
    w56.S1.reg .r13 == some (.load 2 0 4) && loadSym w56.S1.mem 0 0 8 == .retAddr &&
    writesWithin w56.S1 [(0, 0, 8)] && w56.S1.regions == [120, 104, 8]) = true := by
  decide +kernel

theorem w69_ok : (keeps w69.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w69.S0.reg .rax == some (.load 0 56 8) && w69.S0.reg .rbx == some (.load 0 64 8) &&
    w69.S0.reg .rbp == some (.load 0 104 8) && w69.S0.reg .rsp == some (.ptr 0 120) &&
    w69.S0.reg .r12 == some (.load 0 72 8) && w69.S0.reg .r13 == some (.load 0 80 8) &&
    w69.S0.reg .r14 == some (.load 0 88 8) && w69.S0.reg .r15 == some (.load 0 96 8) && w69.S0.mem == [] &&
    w69.S0.regions == [120, 4] &&
    keeps w69.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w69.S1.reg .rbx == some (.load 0 56 8) && w69.S1.reg .rdi == some (.load 0 24 8) &&
    w69.S1.reg .rsp == some (.ptr 0 0) && loadSym w69.S1.mem 0 0 8 == .retAddr && writesWithin w69.S1 [(0, 0, 8)] &&
    w69.S1.regions == [120, 4] && csOk w69.S2 && keeps w69.S2 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w69.S2.reg .rsp == some (.ptr 0 8) && w69.S2.mem == [] && w69.S2.regions == [120, 4] && csOk w69.S3 &&
    keeps w69.S3 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w69.S3.reg .rsp == some (.ptr 0 8) &&
    w69.S3.mem == [] && w69.S3.regions == [120, 4] && keeps w69.S4 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w69.S4.reg .rax == some (.lit 0) && w69.S4.reg .rbx == some (.load 0 64 8) &&
    w69.S4.reg .rbp == some (.load 0 104 8) && w69.S4.reg .rsp == some (.ptr 0 120) &&
    w69.S4.reg .r12 == some (.load 0 72 8) && w69.S4.reg .r13 == some (.load 0 80 8) &&
    w69.S4.reg .r14 == some (.load 0 88 8) && w69.S4.reg .r15 == some (.load 0 96 8) && w69.S4.mem == [] &&
    w69.S4.regions == [120, 4] && csOk w69.S5 && keeps w69.S5 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w69.S5.reg .rdi == some (.load 0 24 8) && w69.S5.reg .rsp == some (.ptr 0 0) &&
    loadSym w69.S5.mem 0 0 8 == .retAddr && writesWithin w69.S5 [(0, 0, 8)] && w69.S5.regions == [120, 4] &&
    keeps w69.S6 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w69.S6.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) && w69.S6.reg .rsp == some (.ptr 0 8) &&
    loadSym w69.S6.mem 0 32 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym w69.S6.mem 1 0 4 == .un .trunc .W32 (.reg .r13) && writesWithin w69.S6 [(0, 32, 40), (1, 0, 4)] &&
    w69.S6.regions == [120, 4] &&
    keeps w69.S7 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w69.S7.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) && w69.S7.reg .rsp == some (.ptr 0 8) &&
    loadSym w69.S7.mem 0 32 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym w69.S7.mem 1 0 4 == .un .trunc .W32 (.reg .r13) && writesWithin w69.S7 [(0, 32, 40), (1, 0, 4)] &&
    w69.S7.regions == [120, 4] && keeps w69.S8 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w69.S8.reg .rax == some (.lit 0) && w69.S8.reg .rbx == some (.load 0 64 8) &&
    w69.S8.reg .rbp == some (.load 0 104 8) && w69.S8.reg .rsp == some (.ptr 0 120) &&
    w69.S8.reg .r12 == some (.load 0 72 8) && w69.S8.reg .r13 == some (.load 0 80 8) &&
    w69.S8.reg .r14 == some (.load 0 88 8) && w69.S8.reg .r15 == some (.load 0 96 8) &&
    loadSym w69.S8.mem 0 32 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym w69.S8.mem 1 0 4 == .un .trunc .W32 (.reg .r13) && writesWithin w69.S8 [(0, 32, 40), (1, 0, 4)] &&
    w69.S8.regions == [120, 4] &&
    keeps w69.S9 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w69.S9.reg .rdi == some (.load 0 24 8) && w69.S9.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) &&
    w69.S9.reg .rsp == some (.ptr 0 0) && loadSym w69.S9.mem 0 0 8 == .retAddr &&
    loadSym w69.S9.mem 0 32 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym w69.S9.mem 1 0 4 == .un .trunc .W32 (.reg .r13) &&
    writesWithin w69.S9 [(0, 0, 8), (0, 32, 40), (1, 0, 4)] && w69.S9.regions == [120, 4] && csOk w69.S10 &&
    keeps w69.S10 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w69.S10.reg .rdi == some (.ptr 0 16) &&
    w69.S10.reg .rsp == some (.ptr 0 0) && loadSym w69.S10.mem 0 0 8 == .retAddr &&
    writesWithin w69.S10 [(0, 0, 8)] && w69.S10.regions == [120, 4]) = true := by
  decide +kernel

theorem w77_ok : (keeps w77.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w77.S0.reg .rbx == some (.load 0 24 8) && w77.S0.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) &&
    w77.S0.reg .rsp == some (.ptr 0 8) && loadSym w77.S0.mem 0 32 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym w77.S0.mem 1 0 4 == .un .trunc .W32 (.reg .r13) && writesWithin w77.S0 [(0, 32, 40), (1, 0, 4)] &&
    w77.S0.regions == [120, 4] &&
    keeps w77.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w77.S1.reg .rbx == some (.load 0 24 8) && w77.S1.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) &&
    w77.S1.reg .rsp == some (.ptr 0 8) && loadSym w77.S1.mem 0 32 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym w77.S1.mem 1 0 4 == .un .trunc .W32 (.reg .r13) && writesWithin w77.S1 [(0, 32, 40), (1, 0, 4)] &&
    w77.S1.regions == [120, 4] && keeps w77.S2 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w77.S2.reg .rax == some (.lit 0) && w77.S2.reg .rbx == some (.load 0 64 8) &&
    w77.S2.reg .rbp == some (.load 0 104 8) && w77.S2.reg .rsp == some (.ptr 0 120) &&
    w77.S2.reg .r12 == some (.load 0 72 8) && w77.S2.reg .r13 == some (.load 0 80 8) &&
    w77.S2.reg .r14 == some (.load 0 88 8) && w77.S2.reg .r15 == some (.load 0 96 8) &&
    loadSym w77.S2.mem 0 32 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym w77.S2.mem 1 0 4 == .un .trunc .W32 (.reg .r13) && writesWithin w77.S2 [(0, 32, 40), (1, 0, 4)] &&
    w77.S2.regions == [120, 4] &&
    keeps w77.S3 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w77.S3.reg .rbx == some (.load 0 24 8) && w77.S3.reg .rdi == some (.load 0 24 8) &&
    w77.S3.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) && w77.S3.reg .rsp == some (.ptr 0 0) &&
    loadSym w77.S3.mem 0 0 8 == .retAddr && loadSym w77.S3.mem 0 32 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym w77.S3.mem 1 0 4 == .un .trunc .W32 (.reg .r13) &&
    writesWithin w77.S3 [(0, 0, 8), (0, 32, 40), (1, 0, 4)] && w77.S3.regions == [120, 4]) = true := by
  decide +kernel

theorem w92_ok : (keeps w92.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w92.S0.reg .rax == some (.lit 0) &&
    w92.S0.reg .rbx == some (.load 0 64 8) && w92.S0.reg .rbp == some (.load 0 104 8) &&
    w92.S0.reg .rsp == some (.ptr 0 120) && w92.S0.reg .r12 == some (.load 0 72 8) &&
    w92.S0.reg .r13 == some (.load 0 80 8) && w92.S0.reg .r14 == some (.load 0 88 8) &&
    w92.S0.reg .r15 == some (.load 0 96 8) && w92.S0.mem == [] && w92.S0.regions == [120]) = true := by
  decide +kernel

theorem w101_ok : (keeps w101.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w101.S0.reg .rax == some (.reg .rbx) && w101.S0.reg .rbx == some (.load 0 64 8) &&
    w101.S0.reg .rbp == some (.load 0 104 8) && w101.S0.reg .rsp == some (.ptr 0 120) &&
    w101.S0.reg .r12 == some (.load 0 72 8) && w101.S0.reg .r13 == some (.load 0 80 8) &&
    w101.S0.reg .r14 == some (.load 0 88 8) && w101.S0.reg .r15 == some (.load 0 96 8) && w101.S0.mem == [] &&
    w101.S0.regions == [120]) = true := by
  decide +kernel

end

end X86.Pilot.PutWalks
