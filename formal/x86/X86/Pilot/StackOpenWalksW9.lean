module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym

/-!
# `stack_open::open`: the walks from directives 1505 to 1650

From `scripts/walkgen.py Stack_open_open` (its draft's walks starting in this range, the cuts of the whole function).
Region 0 is the stack, 5456 bytes up to the return address's end (the body's RSP, `B m`, at 32), each walk's decided
check (`wI_ok`) its leaves' registers, writes and regions.
-/

namespace X86.Pilot.StackOpenWalksW9

open X86.Sym X86.Code.F.Stack_open_open

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w1505` from directive 1505, `.LStack_open_open_178:`; regions 1 at `.reg .r14` -8, 2 at `.load 0 304 8`. -/
def S1505 : SState := (((init [5456, 16, 64] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r14) 1 8).withAlias
    (.load 0 304 8) 2 0
/-- Walk `w1510` from directive 1510, `.LStack_open_open_180:`; regions 1 at `.load 0 304 8`. -/
def S1510 : SState := ((init [5456, 64] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 304 8) 1 0
/-- Walk `w1519` from directive 1519, `.LStack_open_open_183:`; regions 1 at `.load 0 304 8`. -/
def S1519 : SState := ((init [5456, 64] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 304 8) 1 0
/-- Walk `w1524` from directive 1524, `.LStack_open_open_185:`; regions 1 at `.load 0 304 8`. -/
def S1524 : SState := ((init [5456, 64] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 304 8) 1 0
/-- Walk `w1529` from directive 1529, `.LStack_open_open_187:`; regions 1 at `.load 0 304 8`. -/
def S1529 : SState := ((init [5456, 64] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 304 8) 1 0
/-- Walk `w1534` from directive 1534, `.LStack_open_open_189:`; regions 1 at `.load 0 304 8`. -/
def S1534 : SState := ((init [5456, 64] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 304 8) 1 0
/-- Walk `w1539` from directive 1539, `.LStack_open_open_191:`; regions 1 at `.load 0 304 8`. -/
def S1539 : SState := ((init [5456, 64] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 304 8) 1 0
/-- Walk `w1554` from directive 1554, `.LStack_open_open_192:`; regions 1 at `.bin .add .W64 (.load 0 312 8) (.bin
.mul .W64 (.reg .rbx) (.lit 8))`. -/
def S1554 : SState := ((init [5456, 1] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.load 0 312 8) (.bin .mul .W64 (.reg .rbx) (.lit 8))) 1 0
/-- Walk `w1569` from directive 1569, `leaq 304(%rsp), %rdi`. -/
def S1569 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w1574` from directive 1574, `movq 1288(%rsp), %rbx`; regions 1 at `.bin .add .W64 (.reg .r14) (.bin .mul
.W64 (.reg .r15) (.lit 8))`. -/
def S1574 : SState := ((init [5456, 8] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.reg .r14) (.bin .mul .W64 (.reg .r15) (.lit 8))) 1 0
/-- Walk `w1587` from directive 1587, `.LStack_open_open_210:`. -/
def S1587 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w1599` from directive 1599, `movq %rax, %r12`. -/
def S1599 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w1628` from directive 1628, `movq %rax, %r15`. -/
def S1628 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w1650` from directive 1650, `vpxor %xmm0, %xmm0, %xmm0`. -/
def S1650 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4

sym_walk w1505 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1505 S1505
sym_walk w1510 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1510 S1510
sym_walk w1519 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1519 S1519
sym_walk w1524 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1524 S1524
sym_walk w1529 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1529 S1529
sym_walk w1534 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1534 S1534
sym_walk w1539 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1539 S1539
sym_walk w1554 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1554 S1554
sym_walk w1569 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1569 S1569
sym_walk w1574 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1574 S1574
sym_walk w1587 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1587 S1587
sym_walk w1599 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1599 S1599
sym_walk w1628 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1628 S1628
sym_walk w1650 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1650 S1650

theorem w1505_ok : (keeps w1505.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1505.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1505.S0.reg .rsp == some (.ptr 0 32) &&
    w1505.S0.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) && w1505.S0.mem == [] &&
    w1505.S0.regions == [5456, 16, 64] &&
    keeps w1505.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1505.S1.reg .rax == some (.bin .add .W64 (.reg .r15) (.lit 256)) && w1505.S1.reg .rbx == some (.lit 0) &&
    w1505.S1.reg .rbp == some (.ptr 0 376) && w1505.S1.reg .rsp == some (.ptr 0 32) &&
    w1505.S1.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1505.S1.mem 0 208 8 == .bin .add .W64 (.reg .r15) (.lit 256) &&
    loadSym w1505.S1.mem 0 176 8 == .bin .sub .W64 (.load 0 320 8) (.lit 1) &&
    loadSym w1505.S1.mem 0 680 8 == .load 2 24 8 && loadSym w1505.S1.mem 0 672 8 == .load 2 16 8 &&
    loadSym w1505.S1.mem 0 664 8 == .load 2 8 8 && loadSym w1505.S1.mem 0 656 8 == .load 2 0 8 &&
    loadSym w1505.S1.mem 0 712 8 == .load 2 56 8 && loadSym w1505.S1.mem 0 704 8 == .load 2 48 8 &&
    loadSym w1505.S1.mem 0 696 8 == .load 2 40 8 && loadSym w1505.S1.mem 0 688 8 == .load 2 32 8 &&
    loadSym w1505.S1.mem 0 80 8 == .bin .shl .W64 (.load 0 80 8) (.lit 6) &&
    writesWithin w1505.S1 [(0, 80, 88), (0, 176, 184), (0, 208, 216), (0, 656, 720)] &&
    w1505.S1.regions == [5456, 16, 64] &&
    keeps w1505.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1505.S2.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1505.S2.reg .rdi == some (.load 0 472 8) &&
    w1505.S2.reg .rsp == some (.ptr 0 24) && w1505.S2.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1505.S2.mem 0 24 8 == .retAddr && writesWithin w1505.S2 [(0, 24, 32)] &&
    w1505.S2.regions == [5456, 16, 64] &&
    keeps w1505.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1505.S3.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1505.S3.reg .rdi == some (.load 0 448 8) &&
    w1505.S3.reg .rsp == some (.ptr 0 24) && w1505.S3.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1505.S3.mem 0 24 8 == .retAddr && writesWithin w1505.S3 [(0, 24, 32)] &&
    w1505.S3.regions == [5456, 16, 64] &&
    keeps w1505.S4 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1505.S4.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1505.S4.reg .rdi == some (.ptr 0 488) &&
    w1505.S4.reg .rsp == some (.ptr 0 24) && w1505.S4.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1505.S4.mem 0 24 8 == .retAddr && writesWithin w1505.S4 [(0, 24, 32)] &&
    w1505.S4.regions == [5456, 16, 64] &&
    keeps w1505.S5 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1505.S5.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1505.S5.reg .rdi == some (.load 0 424 8) &&
    w1505.S5.reg .rsp == some (.ptr 0 24) && w1505.S5.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1505.S5.mem 0 24 8 == .retAddr && writesWithin w1505.S5 [(0, 24, 32)] &&
    w1505.S5.regions == [5456, 16, 64] &&
    keeps w1505.S6 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1505.S6.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1505.S6.reg .rdi == some (.load 0 392 8) &&
    w1505.S6.reg .rsp == some (.ptr 0 24) && w1505.S6.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1505.S6.mem 0 24 8 == .retAddr && writesWithin w1505.S6 [(0, 24, 32)] &&
    w1505.S6.regions == [5456, 16, 64] && csOk w1505.S7 &&
    keeps w1505.S7 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1505.S7.reg .rdi == some (.load 1 8 8) &&
    w1505.S7.reg .rsp == some (.ptr 0 24) && loadSym w1505.S7.mem 0 24 8 == .retAddr &&
    writesWithin w1505.S7 [(0, 24, 32)] && w1505.S7.regions == [5456, 16, 64]) = true := by
  decide +kernel

theorem w1510_ok : (keeps w1510.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1510.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1510.S0.reg .rsp == some (.ptr 0 32) &&
    w1510.S0.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) && w1510.S0.mem == [] &&
    w1510.S0.regions == [5456, 64] &&
    keeps w1510.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1510.S1.reg .rax == some (.bin .add .W64 (.reg .r15) (.lit 256)) && w1510.S1.reg .rbx == some (.lit 0) &&
    w1510.S1.reg .rbp == some (.ptr 0 376) && w1510.S1.reg .rsp == some (.ptr 0 32) &&
    w1510.S1.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1510.S1.mem 0 208 8 == .bin .add .W64 (.reg .r15) (.lit 256) &&
    loadSym w1510.S1.mem 0 176 8 == .bin .sub .W64 (.load 0 320 8) (.lit 1) &&
    loadSym w1510.S1.mem 0 680 8 == .load 1 24 8 && loadSym w1510.S1.mem 0 672 8 == .load 1 16 8 &&
    loadSym w1510.S1.mem 0 664 8 == .load 1 8 8 && loadSym w1510.S1.mem 0 656 8 == .load 1 0 8 &&
    loadSym w1510.S1.mem 0 712 8 == .load 1 56 8 && loadSym w1510.S1.mem 0 704 8 == .load 1 48 8 &&
    loadSym w1510.S1.mem 0 696 8 == .load 1 40 8 && loadSym w1510.S1.mem 0 688 8 == .load 1 32 8 &&
    loadSym w1510.S1.mem 0 80 8 == .bin .shl .W64 (.load 0 80 8) (.lit 6) &&
    writesWithin w1510.S1 [(0, 80, 88), (0, 176, 184), (0, 208, 216), (0, 656, 720)] &&
    w1510.S1.regions == [5456, 64] &&
    keeps w1510.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1510.S2.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1510.S2.reg .rdi == some (.load 0 472 8) &&
    w1510.S2.reg .rsp == some (.ptr 0 24) && w1510.S2.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1510.S2.mem 0 24 8 == .retAddr && writesWithin w1510.S2 [(0, 24, 32)] &&
    w1510.S2.regions == [5456, 64] &&
    keeps w1510.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1510.S3.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1510.S3.reg .rdi == some (.load 0 448 8) &&
    w1510.S3.reg .rsp == some (.ptr 0 24) && w1510.S3.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1510.S3.mem 0 24 8 == .retAddr && writesWithin w1510.S3 [(0, 24, 32)] &&
    w1510.S3.regions == [5456, 64] &&
    keeps w1510.S4 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1510.S4.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1510.S4.reg .rdi == some (.ptr 0 488) &&
    w1510.S4.reg .rsp == some (.ptr 0 24) && w1510.S4.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1510.S4.mem 0 24 8 == .retAddr && writesWithin w1510.S4 [(0, 24, 32)] &&
    w1510.S4.regions == [5456, 64] &&
    keeps w1510.S5 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1510.S5.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1510.S5.reg .rdi == some (.load 0 424 8) &&
    w1510.S5.reg .rsp == some (.ptr 0 24) && w1510.S5.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1510.S5.mem 0 24 8 == .retAddr && writesWithin w1510.S5 [(0, 24, 32)] &&
    w1510.S5.regions == [5456, 64] &&
    keeps w1510.S6 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1510.S6.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1510.S6.reg .rdi == some (.load 0 392 8) &&
    w1510.S6.reg .rsp == some (.ptr 0 24) && w1510.S6.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1510.S6.mem 0 24 8 == .retAddr && writesWithin w1510.S6 [(0, 24, 32)] &&
    w1510.S6.regions == [5456, 64]) = true := by
  decide +kernel

theorem w1519_ok : (keeps w1519.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1519.S0.reg .rax == some (.bin .add .W64 (.reg .r15) (.lit 256)) && w1519.S0.reg .rbx == some (.lit 0) &&
    w1519.S0.reg .rbp == some (.ptr 0 376) && w1519.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w1519.S0.mem 0 208 8 == .bin .add .W64 (.reg .r15) (.lit 256) &&
    loadSym w1519.S0.mem 0 176 8 == .bin .sub .W64 (.load 0 320 8) (.lit 1) &&
    loadSym w1519.S0.mem 0 680 8 == .load 1 24 8 && loadSym w1519.S0.mem 0 672 8 == .load 1 16 8 &&
    loadSym w1519.S0.mem 0 664 8 == .load 1 8 8 && loadSym w1519.S0.mem 0 656 8 == .load 1 0 8 &&
    loadSym w1519.S0.mem 0 712 8 == .load 1 56 8 && loadSym w1519.S0.mem 0 704 8 == .load 1 48 8 &&
    loadSym w1519.S0.mem 0 696 8 == .load 1 40 8 && loadSym w1519.S0.mem 0 688 8 == .load 1 32 8 &&
    loadSym w1519.S0.mem 0 80 8 == .bin .shl .W64 (.load 0 80 8) (.lit 6) &&
    writesWithin w1519.S0 [(0, 80, 88), (0, 176, 184), (0, 208, 216), (0, 656, 720)] &&
    w1519.S0.regions == [5456, 64] && csOk w1519.S1 &&
    keeps w1519.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1519.S1.reg .rdi == some (.load 0 472 8) &&
    w1519.S1.reg .rsp == some (.ptr 0 24) && loadSym w1519.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1519.S1 [(0, 24, 32)] && w1519.S1.regions == [5456, 64] && csOk w1519.S2 &&
    keeps w1519.S2 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1519.S2.reg .rdi == some (.load 0 448 8) &&
    w1519.S2.reg .rsp == some (.ptr 0 24) && loadSym w1519.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1519.S2 [(0, 24, 32)] && w1519.S2.regions == [5456, 64] && csOk w1519.S3 &&
    keeps w1519.S3 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1519.S3.reg .rdi == some (.ptr 0 488) &&
    w1519.S3.reg .rsp == some (.ptr 0 24) && loadSym w1519.S3.mem 0 24 8 == .retAddr &&
    writesWithin w1519.S3 [(0, 24, 32)] && w1519.S3.regions == [5456, 64] && csOk w1519.S4 &&
    keeps w1519.S4 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1519.S4.reg .rdi == some (.load 0 424 8) &&
    w1519.S4.reg .rsp == some (.ptr 0 24) && loadSym w1519.S4.mem 0 24 8 == .retAddr &&
    writesWithin w1519.S4 [(0, 24, 32)] && w1519.S4.regions == [5456, 64]) = true := by
  decide +kernel

theorem w1524_ok : (keeps w1524.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1524.S0.reg .rax == some (.bin .add .W64 (.reg .r15) (.lit 256)) && w1524.S0.reg .rbx == some (.lit 0) &&
    w1524.S0.reg .rbp == some (.ptr 0 376) && w1524.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w1524.S0.mem 0 208 8 == .bin .add .W64 (.reg .r15) (.lit 256) &&
    loadSym w1524.S0.mem 0 176 8 == .bin .sub .W64 (.load 0 320 8) (.lit 1) &&
    loadSym w1524.S0.mem 0 680 8 == .load 1 24 8 && loadSym w1524.S0.mem 0 672 8 == .load 1 16 8 &&
    loadSym w1524.S0.mem 0 664 8 == .load 1 8 8 && loadSym w1524.S0.mem 0 656 8 == .load 1 0 8 &&
    loadSym w1524.S0.mem 0 712 8 == .load 1 56 8 && loadSym w1524.S0.mem 0 704 8 == .load 1 48 8 &&
    loadSym w1524.S0.mem 0 696 8 == .load 1 40 8 && loadSym w1524.S0.mem 0 688 8 == .load 1 32 8 &&
    loadSym w1524.S0.mem 0 80 8 == .bin .shl .W64 (.load 0 80 8) (.lit 6) &&
    writesWithin w1524.S0 [(0, 80, 88), (0, 176, 184), (0, 208, 216), (0, 656, 720)] &&
    w1524.S0.regions == [5456, 64] && csOk w1524.S1 &&
    keeps w1524.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1524.S1.reg .rdi == some (.load 0 472 8) &&
    w1524.S1.reg .rsp == some (.ptr 0 24) && loadSym w1524.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1524.S1 [(0, 24, 32)] && w1524.S1.regions == [5456, 64] && csOk w1524.S2 &&
    keeps w1524.S2 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1524.S2.reg .rdi == some (.load 0 448 8) &&
    w1524.S2.reg .rsp == some (.ptr 0 24) && loadSym w1524.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1524.S2 [(0, 24, 32)] && w1524.S2.regions == [5456, 64] && csOk w1524.S3 &&
    keeps w1524.S3 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1524.S3.reg .rdi == some (.ptr 0 488) &&
    w1524.S3.reg .rsp == some (.ptr 0 24) && loadSym w1524.S3.mem 0 24 8 == .retAddr &&
    writesWithin w1524.S3 [(0, 24, 32)] && w1524.S3.regions == [5456, 64]) = true := by
  decide +kernel

theorem w1529_ok : (keeps w1529.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1529.S0.reg .rax == some (.bin .add .W64 (.reg .r15) (.lit 256)) && w1529.S0.reg .rbx == some (.lit 0) &&
    w1529.S0.reg .rbp == some (.ptr 0 376) && w1529.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w1529.S0.mem 0 208 8 == .bin .add .W64 (.reg .r15) (.lit 256) &&
    loadSym w1529.S0.mem 0 176 8 == .bin .sub .W64 (.load 0 320 8) (.lit 1) &&
    loadSym w1529.S0.mem 0 680 8 == .load 1 24 8 && loadSym w1529.S0.mem 0 672 8 == .load 1 16 8 &&
    loadSym w1529.S0.mem 0 664 8 == .load 1 8 8 && loadSym w1529.S0.mem 0 656 8 == .load 1 0 8 &&
    loadSym w1529.S0.mem 0 712 8 == .load 1 56 8 && loadSym w1529.S0.mem 0 704 8 == .load 1 48 8 &&
    loadSym w1529.S0.mem 0 696 8 == .load 1 40 8 && loadSym w1529.S0.mem 0 688 8 == .load 1 32 8 &&
    loadSym w1529.S0.mem 0 80 8 == .bin .shl .W64 (.load 0 80 8) (.lit 6) &&
    writesWithin w1529.S0 [(0, 80, 88), (0, 176, 184), (0, 208, 216), (0, 656, 720)] &&
    w1529.S0.regions == [5456, 64] && csOk w1529.S1 &&
    keeps w1529.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1529.S1.reg .rdi == some (.load 0 472 8) &&
    w1529.S1.reg .rsp == some (.ptr 0 24) && loadSym w1529.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1529.S1 [(0, 24, 32)] && w1529.S1.regions == [5456, 64] && csOk w1529.S2 &&
    keeps w1529.S2 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1529.S2.reg .rdi == some (.load 0 448 8) &&
    w1529.S2.reg .rsp == some (.ptr 0 24) && loadSym w1529.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1529.S2 [(0, 24, 32)] && w1529.S2.regions == [5456, 64]) = true := by
  decide +kernel

theorem w1534_ok : (keeps w1534.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1534.S0.reg .rax == some (.bin .add .W64 (.reg .r15) (.lit 256)) && w1534.S0.reg .rbx == some (.lit 0) &&
    w1534.S0.reg .rbp == some (.ptr 0 376) && w1534.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w1534.S0.mem 0 208 8 == .bin .add .W64 (.reg .r15) (.lit 256) &&
    loadSym w1534.S0.mem 0 176 8 == .bin .sub .W64 (.load 0 320 8) (.lit 1) &&
    loadSym w1534.S0.mem 0 680 8 == .load 1 24 8 && loadSym w1534.S0.mem 0 672 8 == .load 1 16 8 &&
    loadSym w1534.S0.mem 0 664 8 == .load 1 8 8 && loadSym w1534.S0.mem 0 656 8 == .load 1 0 8 &&
    loadSym w1534.S0.mem 0 712 8 == .load 1 56 8 && loadSym w1534.S0.mem 0 704 8 == .load 1 48 8 &&
    loadSym w1534.S0.mem 0 696 8 == .load 1 40 8 && loadSym w1534.S0.mem 0 688 8 == .load 1 32 8 &&
    loadSym w1534.S0.mem 0 80 8 == .bin .shl .W64 (.load 0 80 8) (.lit 6) &&
    writesWithin w1534.S0 [(0, 80, 88), (0, 176, 184), (0, 208, 216), (0, 656, 720)] &&
    w1534.S0.regions == [5456, 64] && csOk w1534.S1 &&
    keeps w1534.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1534.S1.reg .rdi == some (.load 0 472 8) &&
    w1534.S1.reg .rsp == some (.ptr 0 24) && loadSym w1534.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1534.S1 [(0, 24, 32)] && w1534.S1.regions == [5456, 64]) = true := by
  decide +kernel

theorem w1539_ok : (keeps w1539.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1539.S0.reg .rax == some (.bin .add .W64 (.reg .r15) (.lit 256)) && w1539.S0.reg .rbx == some (.lit 0) &&
    w1539.S0.reg .rbp == some (.ptr 0 376) && w1539.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w1539.S0.mem 0 208 8 == .bin .add .W64 (.reg .r15) (.lit 256) &&
    loadSym w1539.S0.mem 0 176 8 == .bin .sub .W64 (.load 0 320 8) (.lit 1) &&
    loadSym w1539.S0.mem 0 680 8 == .load 1 24 8 && loadSym w1539.S0.mem 0 672 8 == .load 1 16 8 &&
    loadSym w1539.S0.mem 0 664 8 == .load 1 8 8 && loadSym w1539.S0.mem 0 656 8 == .load 1 0 8 &&
    loadSym w1539.S0.mem 0 712 8 == .load 1 56 8 && loadSym w1539.S0.mem 0 704 8 == .load 1 48 8 &&
    loadSym w1539.S0.mem 0 696 8 == .load 1 40 8 && loadSym w1539.S0.mem 0 688 8 == .load 1 32 8 &&
    loadSym w1539.S0.mem 0 80 8 == .bin .shl .W64 (.load 0 80 8) (.lit 6) &&
    writesWithin w1539.S0 [(0, 80, 88), (0, 176, 184), (0, 208, 216), (0, 656, 720)] &&
    w1539.S0.regions == [5456, 64]) = true := by
  decide +kernel

theorem w1554_ok : (
    keeps w1554.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1554.S0.reg .rbp == some (.ptr 0 376) && w1554.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w1554.S0.mem 0 48 8 == .reg .rbx && writesWithin w1554.S0 [(0, 48, 56)] &&
    w1554.S0.regions == [5456, 1] &&
    keeps w1554.S1 [.rax, .rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1554.S1.reg .rcx == some (.load 0 704 8) && w1554.S1.reg .rbp == some (.ptr 0 376) &&
    w1554.S1.reg .rsp == some (.ptr 0 32) && loadSym w1554.S1.mem 0 48 8 == .reg .rbx &&
    writesWithin w1554.S1 [(0, 48, 56)] && w1554.S1.regions == [5456, 1] &&
    keeps w1554.S2 [.rbx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1554.S2.reg .rax == some (.load 0 672 8) && w1554.S2.reg .rcx == some (.load 0 704 8) &&
    w1554.S2.reg .rdx == some (.lit 0) && w1554.S2.reg .rbp == some (.ptr 0 376) &&
    w1554.S2.reg .rsp == some (.ptr 0 32) && loadSym w1554.S2.mem 0 48 8 == .reg .rbx &&
    writesWithin w1554.S2 [(0, 48, 56)] && w1554.S2.regions == [5456, 1] &&
    keeps w1554.S3 [.r8, .r9, .r10, .r11, .r12, .r13] &&
    w1554.S3.reg .rax == some (.bin .merge .W8 (.reg .rax) (.un .trunc .W8 (.load 1 0 1))) &&
w1554.S3.reg .rbx == some (.bin .shl .W64 (.lit 1) (.bin .merge .W8 (.reg .rax) (.un .trunc .W8 (.load 1 0 1)))) &&
w1554.S3.reg .rcx == some (.bin .shl .W64 (.lit 1) (.bin .merge .W8 (.reg .rax) (.un .trunc .W8 (.load 1 0 1)))) &&
    w1554.S3.reg .rdx == some (.reg .r12) && w1554.S3.reg .rsi == some (.load 0 96 8) &&
    w1554.S3.reg .rdi == some (.ptr 0 1296) && w1554.S3.reg .rbp == some (.ptr 0 376) &&
    w1554.S3.reg .rsp == some (.ptr 0 24) && w1554.S3.reg .r14 == some (.load 0 312 8) &&
    w1554.S3.reg .r15 == some (.reg .rbx) && loadSym w1554.S3.mem 0 24 8 == .retAddr &&
    loadSym w1554.S3.mem 0 48 8 == .reg .rbx && writesWithin w1554.S3 [(0, 24, 32), (0, 48, 56)] &&
    w1554.S3.regions == [5456, 1]) = true := by
  decide +kernel

theorem w1569_ok : (keeps w1569.S0 [.rax, .rbx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1569.S0.reg .rcx == some (.reg .rbx) && w1569.S0.reg .rdx == some (.load 0 88 8) &&
    w1569.S0.reg .rsi == some (.load 0 72 8) && w1569.S0.reg .rdi == some (.ptr 0 336) &&
    w1569.S0.reg .rbp == some (.ptr 0 376) && w1569.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w1569.S0.mem 0 24 8 == .retAddr && writesWithin w1569.S0 [(0, 24, 32)] &&
    w1569.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1574_ok : (keeps w1574.S0 [.rdx, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w1574.S0.reg .rax == some (.load 1 0 8) && w1574.S0.reg .rbx == some (.load 0 1320 8) &&
    w1574.S0.reg .rcx == some (.load 0 1312 8) && w1574.S0.reg .rsi == some (.load 0 368 8) &&
    w1574.S0.reg .rdi == some (.load 0 352 8) && w1574.S0.reg .rbp == some (.load 0 1312 8) &&
    w1574.S0.reg .rsp == some (.ptr 0 24) && w1574.S0.reg .r14 == some (.load 0 360 8) &&
    w1574.S0.reg .r15 == some (.load 0 352 8) && loadSym w1574.S0.mem 0 24 8 == .retAddr &&
    loadSym w1574.S0.mem 0 56 8 == .load 1 0 8 && loadSym w1574.S0.mem 0 408 8 == .load 0 1328 8 &&
    loadSym w1574.S0.mem 0 400 8 == .load 0 1320 8 && loadSym w1574.S0.mem 0 384 8 == .load 0 1304 8 &&
    loadSym w1574.S0.mem 0 376 8 == .load 0 1296 8 && loadSym w1574.S0.mem 0 392 8 == .load 0 1312 8 &&
    writesWithin w1574.S0 [(0, 24, 32), (0, 56, 64), (0, 376, 416)] && w1574.S0.regions == [5456, 8] &&
    keeps w1574.S1 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1574.S1.reg .rax == some (.load 1 0 8) && w1574.S1.reg .rbx == some (.load 0 1320 8) &&
    w1574.S1.reg .rcx == some (.load 0 1312 8) && w1574.S1.reg .rbp == some (.ptr 0 376) &&
    w1574.S1.reg .rsp == some (.ptr 0 32) && w1574.S1.reg .r13 == some (.lit 0) &&
    loadSym w1574.S1.mem 0 56 8 == .load 1 0 8 && loadSym w1574.S1.mem 0 408 8 == .load 0 1328 8 &&
    loadSym w1574.S1.mem 0 400 8 == .load 0 1320 8 && loadSym w1574.S1.mem 0 384 8 == .load 0 1304 8 &&
    loadSym w1574.S1.mem 0 376 8 == .load 0 1296 8 && loadSym w1574.S1.mem 0 392 8 == .load 0 1312 8 &&
    writesWithin w1574.S1 [(0, 56, 64), (0, 376, 416)] && w1574.S1.regions == [5456, 8]) = true := by
  decide +kernel

theorem w1587_ok : (keeps w1587.S0 [.rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1587.S0.reg .rax == some (.bin .and .W32 (.load 0 400 8) (.lit 4095)) &&
w1587.S0.reg .rbx == some (.bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 (.load 0 400 8) (.lit 12)) (.lit
      18446744073709551615)) (.ite (.cmp .ult .W64 (.bin .and .W32 (.load 0 400 8) (.lit 4095)) (.lit 1)) (.lit 1)
      (.lit 0))) && w1587.S0.reg .rsi == some (.load 0 368 8) && w1587.S0.reg .rdi == some (.load 0 352 8) &&
    w1587.S0.reg .rbp == some (.ptr 0 376) && w1587.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w1587.S0.mem 0 24 8 == .retAddr &&
loadSym w1587.S0.mem 0 1024 8 == .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 (.load 0 400 8) (.lit 12)) (.lit
      18446744073709551615)) (.ite (.cmp .ult .W64 (.bin .and .W32 (.load 0 400 8) (.lit 4095)) (.lit 1)) (.lit 1)
      (.lit 0)) && loadSym w1587.S0.mem 0 1016 8 == .load 0 400 8 &&
    writesWithin w1587.S0 [(0, 24, 32), (0, 1016, 1032)] && w1587.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1599_ok : (keeps w1599.S0 [.rcx, .r8, .r9, .r10, .r11, .r13] && w1599.S0.reg .rax == some (.ptr 0 920) &&
    w1599.S0.reg .rdx == some (.ptr 0 1296) &&
w1599.S0.reg .rsi == some (.un .trunc .W32 (.label
      "_RINvNvMCs48I2BCgYXOC_15stable_parallelNtB5_4Task3new4callNCINvB5_8for_eachNCINvB5_11map_c\
        ollectANtNtNtCskB3gjX9qNab_17stable_primitives5field8gf2_64x24F128j4_NCINvB5_11fold_reduce\
        B1v_NCNvXs0_NtCs0YqWd25m9hN_10stable_pcs4whirNtB33_5DenseNtB33_10FoldRounds5table0NCINvB5_\
        10map_reduceB1v_B2V_NCB2X_s_0NCB2X_s0_0E0RB4M_E0E0E0EB35_"
      )) &&
w1599.S0.reg .rdi == some (.ite (.cmp .ult .W64 (.bin .mul .W64 (.bin .shr .W64 (.reg .rax) (.lit 1)) (.reg .rbx))
      (.lit 128)) (.bin .mul .W64 (.bin .shr .W64 (.reg .rax) (.lit 1)) (.reg .rbx)) (.lit 128)) &&
    w1599.S0.reg .rbp == some (.lit 0) && w1599.S0.reg .rsp == some (.ptr 0 24) &&
    w1599.S0.reg .r12 == some (.bin .mul .W64 (.bin .shr .W64 (.reg .rax) (.lit 1)) (.reg .rbx)) &&
w1599.S0.reg .r14 == some (.ite (.cmp .ult .W64 (.bin .mul .W64 (.bin .shr .W64 (.reg .rax) (.lit 1)) (.reg .rbx))
      (.lit 128)) (.bin .mul .W64 (.bin .shr .W64 (.reg .rax) (.lit 1)) (.reg .rbx)) (.lit 128)) &&
    w1599.S0.reg .r15 == some (.lit 8) && loadSym w1599.S0.mem 0 24 8 == .retAddr &&
    loadSym w1599.S0.mem 0 1328 8 == .lit 8 && loadSym w1599.S0.mem 0 1320 8 == .ptr 0 920 &&
    loadSym w1599.S0.mem 0 1312 8 == .ptr 0 1040 && loadSym w1599.S0.mem 0 1304 8 == .ptr 0 1032 &&
    loadSym w1599.S0.mem 0 1296 8 == .ptr 0 71 &&
loadSym w1599.S0.mem 0 1040 8 == .ite (.cmp .ult .W64 (.bin .mul .W64 (.bin .shr .W64 (.reg .rax) (.lit 1)) (.reg
      .rbx)) (.lit 128)) (.bin .mul .W64 (.bin .shr .W64 (.reg .rax) (.lit 1)) (.reg .rbx)) (.lit 128) &&
    loadSym w1599.S0.mem 0 928 8 == .ptr 0 1048 && loadSym w1599.S0.mem 0 920 8 == .ptr 0 71 &&
    loadSym w1599.S0.mem 0 1032 8 == .bin .mul .W64 (.bin .shr .W64 (.reg .rax) (.lit 1)) (.reg .rbx) &&
    loadSym w1599.S0.mem 0 1080 8 == .ptr 0 1016 && loadSym w1599.S0.mem 0 1072 8 == .ptr 0 408 &&
    loadSym w1599.S0.mem 0 1064 8 == .ptr 0 376 && loadSym w1599.S0.mem 0 1056 8 == .ptr 0 336 &&
    loadSym w1599.S0.mem 0 1048 8 == .ptr 0 1024 &&
    writesWithin w1599.S0 [(0, 24, 32), (0, 920, 936), (0, 1032, 1088), (0, 1296, 1336)] &&
    w1599.S0.regions == [5456] && keeps w1599.S1 [.rcx, .rdx, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w1599.S1.reg .rax == some (.ptr 0 1048) && w1599.S1.reg .rsi == some (.lit 8) &&
    w1599.S1.reg .rbp == some (.ptr 0 376) && w1599.S1.reg .rsp == some (.ptr 0 24) &&
    w1599.S1.reg .r12 == some (.bin .mul .W64 (.bin .shr .W64 (.reg .rax) (.lit 1)) (.reg .rbx)) &&
w1599.S1.reg .r14 == some (.ite (.cmp .ult .W64 (.bin .mul .W64 (.bin .shr .W64 (.reg .rax) (.lit 1)) (.reg .rbx))
      (.lit 128)) (.bin .mul .W64 (.bin .shr .W64 (.reg .rax) (.lit 1)) (.reg .rbx)) (.lit 128)) &&
    loadSym w1599.S1.mem 0 24 8 == .retAddr &&
loadSym w1599.S1.mem 0 1040 8 == .ite (.cmp .ult .W64 (.bin .mul .W64 (.bin .shr .W64 (.reg .rax) (.lit 1)) (.reg
      .rbx)) (.lit 128)) (.bin .mul .W64 (.bin .shr .W64 (.reg .rax) (.lit 1)) (.reg .rbx)) (.lit 128) &&
    loadSym w1599.S1.mem 0 928 8 == .ptr 0 1048 && loadSym w1599.S1.mem 0 920 8 == .ptr 0 71 &&
    loadSym w1599.S1.mem 0 1032 8 == .bin .mul .W64 (.bin .shr .W64 (.reg .rax) (.lit 1)) (.reg .rbx) &&
    loadSym w1599.S1.mem 0 1080 8 == .ptr 0 1016 && loadSym w1599.S1.mem 0 1072 8 == .ptr 0 408 &&
    loadSym w1599.S1.mem 0 1064 8 == .ptr 0 376 && loadSym w1599.S1.mem 0 1056 8 == .ptr 0 336 &&
    loadSym w1599.S1.mem 0 1048 8 == .ptr 0 1024 &&
    writesWithin w1599.S1 [(0, 24, 32), (0, 920, 936), (0, 1032, 1088)] && w1599.S1.regions == [5456]) = true := by
  decide +kernel

theorem w1628_ok : (keeps w1628.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1628.S0.reg .rbp == some (.reg .r14) && w1628.S0.reg .rsp == some (.ptr 0 32) &&
    w1628.S0.reg .r15 == some (.reg .rax) && w1628.S0.mem == [] && w1628.S0.regions == [5456] &&
    keeps w1628.S1 [.rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14] && w1628.S1.reg .rax == some (.ptr 0 920) &&
    w1628.S1.reg .rdx == some (.ptr 0 1296) &&
w1628.S1.reg .rsi == some (.un .trunc .W32 (.label
      "_RINvNvMCs48I2BCgYXOC_15stable_parallelNtB5_4Task3new4callNCINvB5_8for_eachNCINvB5_11map_c\
        ollectANtNtNtCskB3gjX9qNab_17stable_primitives5field8gf2_64x24F128j4_NCINvB5_11fold_reduce\
        B1v_NCNvXs0_NtCs0YqWd25m9hN_10stable_pcs4whirNtB33_5DenseNtB33_10FoldRounds5table0NCINvB5_\
        10map_reduceB1v_B2V_NCB2X_s_0NCB2X_s0_0E0RB4M_E0E0E0EB35_"
      )) && w1628.S1.reg .rdi == some (.reg .r14) && w1628.S1.reg .rbp == some (.reg .r14) &&
    w1628.S1.reg .rsp == some (.ptr 0 24) && w1628.S1.reg .r15 == some (.reg .rax) &&
    loadSym w1628.S1.mem 0 24 8 == .retAddr && loadSym w1628.S1.mem 0 1328 8 == .reg .rax &&
    loadSym w1628.S1.mem 0 1320 8 == .ptr 0 920 && loadSym w1628.S1.mem 0 1312 8 == .ptr 0 1040 &&
    loadSym w1628.S1.mem 0 1304 8 == .ptr 0 1032 && loadSym w1628.S1.mem 0 1296 8 == .ptr 0 71 &&
    writesWithin w1628.S1 [(0, 24, 32), (0, 1296, 1336)] && w1628.S1.regions == [5456]) = true := by
  decide +kernel

theorem w1650_ok : (keeps w1650.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w1650.S0.reg .rdx == some (.lit 4) && w1650.S0.reg .rsi == some (.ptr 0 1296) &&
    w1650.S0.reg .rdi == some (.load 0 136 8) && w1650.S0.reg .rsp == some (.ptr 0 24) &&
    w1650.S0.reg .r13 == some (.ptr 0 1296) && w1650.S0.reg .r15 == some (.load 0 136 8) &&
    loadSym w1650.S0.mem 0 24 8 == .retAddr && loadSym w1650.S0.mem 0 1320 8 == .lit 0 &&
    loadSym w1650.S0.mem 0 1312 8 == .lit 0 && loadSym w1650.S0.mem 0 1304 8 == .lit 0 &&
    loadSym w1650.S0.mem 0 1296 8 == .lit 0 && loadSym w1650.S0.mem 0 1352 8 == .lit 0 &&
    loadSym w1650.S0.mem 0 1344 8 == .lit 0 && loadSym w1650.S0.mem 0 1336 8 == .lit 0 &&
    loadSym w1650.S0.mem 0 1328 8 == .lit 0 && loadSym w1650.S0.mem 0 40 8 == .reg .r13 &&
    loadSym w1650.S0.mem 0 616 8 == .lit 0 && loadSym w1650.S0.mem 0 608 8 == .lit 0 &&
    loadSym w1650.S0.mem 0 600 8 == .lit 0 && loadSym w1650.S0.mem 0 592 8 == .lit 0 &&
    loadSym w1650.S0.mem 0 648 8 == .lit 0 && loadSym w1650.S0.mem 0 640 8 == .lit 0 &&
    loadSym w1650.S0.mem 0 632 8 == .lit 0 && loadSym w1650.S0.mem 0 624 8 == .lit 0 &&
    writesWithin w1650.S0 [(0, 24, 32), (0, 40, 48), (0, 592, 656), (0, 1296, 1360)] && w1650.S0.regions == [5456] &&
    csOk w1650.S1 && keeps w1650.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w1650.S1.reg .rdi == some (.reg .r15) && w1650.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w1650.S1.mem 0 24 8 == .retAddr && loadSym w1650.S1.mem 0 40 8 == .reg .r13 &&
    loadSym w1650.S1.mem 0 616 8 == .lit 0 && loadSym w1650.S1.mem 0 608 8 == .lit 0 &&
    loadSym w1650.S1.mem 0 600 8 == .lit 0 && loadSym w1650.S1.mem 0 592 8 == .lit 0 &&
    loadSym w1650.S1.mem 0 648 8 == .lit 0 && loadSym w1650.S1.mem 0 640 8 == .lit 0 &&
    loadSym w1650.S1.mem 0 632 8 == .lit 0 && loadSym w1650.S1.mem 0 624 8 == .lit 0 &&
    writesWithin w1650.S1 [(0, 24, 32), (0, 40, 48), (0, 592, 656)] && w1650.S1.regions == [5456] &&
    keeps w1650.S2 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1650.S2.reg .rax == some (.reg .r15) && w1650.S2.reg .rbx == some (.bin .add .W64 (.reg .r15) (.reg .rbx)) &&
    w1650.S2.reg .rdi == some (.ptr 0 1304) && w1650.S2.reg .rsp == some (.ptr 0 32) &&
    loadSym w1650.S2.mem 0 616 8 == .lit 0 && loadSym w1650.S2.mem 0 608 8 == .lit 0 &&
    loadSym w1650.S2.mem 0 600 8 == .lit 0 && loadSym w1650.S2.mem 0 592 8 == .lit 0 &&
    loadSym w1650.S2.mem 0 648 8 == .lit 0 && loadSym w1650.S2.mem 0 640 8 == .lit 0 &&
    loadSym w1650.S2.mem 0 632 8 == .lit 0 && loadSym w1650.S2.mem 0 624 8 == .lit 0 &&
    writesWithin w1650.S2 [(0, 592, 656)] && w1650.S2.regions == [5456]) = true := by
  decide +kernel

end

end X86.Pilot.StackOpenWalksW9
