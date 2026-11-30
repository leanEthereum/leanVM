module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym

/-!
# `stack_open::open`: the walks from directives 1658 to 1876

From `scripts/walkgen.py Stack_open_open` (its draft's walks starting in this range, the cuts of the whole function).
Region 0 is the stack, 5456 bytes up to the return address's end (the body's RSP, `B m`, at 32), each walk's decided
check (`wI_ok`) its leaves' registers, writes and regions.
-/

namespace X86.Pilot.StackOpenWalksW10

open X86.Sym X86.Code.F.Stack_open_open

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w1658` from directive 1658, `.LStack_open_open_215:`; regions 1 at `.reg .rax`. -/
def S1658 : SState := ((init [5456, 64] [(.rdi, .ptr 0 1304), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rax)
    1 0
/-- Walk `w1692` from directive 1692, `.LStack_open_open_220:`. -/
def S1692 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1704` from directive 1704, `movq %r15, %rdi`. -/
def S1704 : SState := (init [5456] [(.r13, .ptr 0 1296), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1707` from directive 1707, `movq %r15, %rdi`. -/
def S1707 : SState := (init [5456] [(.r13, .ptr 0 1296), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1709` from directive 1709, `movq %rax, %rbx`. -/
def S1709 : SState := (init [5456] [(.r13, .ptr 0 1296), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1713` from directive 1713, `movq %rbx, 560(%rsp)`. -/
def S1713 : SState := (init [5456] [(.r13, .ptr 0 1296), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1733` from directive 1733, `movq 224(%rsp), %rax`. -/
def S1733 : SState := (init [5456] [(.r13, .ptr 0 1296), (.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w1740` from directive 1740, `movq 352(%rsp), %r15`. -/
def S1740 : SState := (init [5456] [(.r13, .ptr 0 1296), (.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w1748` from directive 1748, `cmpq %r12, 344(%rsp)`. -/
def S1748 : SState := (init [5456] [(.r13, .ptr 0 1296), (.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w1753` from directive 1753, `.LStack_open_open_222:`. -/
def S1753 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w1770` from directive 1770, `cmpq $1, %rax`. -/
def S1770 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1785` from directive 1785, `.LStack_open_open_227:`. -/
def S1785 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1790` from directive 1790, `.LStack_open_open_229:`. -/
def S1790 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1808` from directive 1808, `movq %rax, 8(%rsp)`; regions 1 at `.bin .add .W64 (.load 0 312 8) (.bin
.mul .W64 (.bin .add .W64 (.load 0 48 8) (.lit 1)) (.lit 8))`, 2 at `.bin .add .W64 (.load 0 912 8) (.bin .mul
.W64 (.bin .add .W64 (.load 0 48 8) (.lit 1)) (.lit 8))`. -/
def S1808 : SState := (((init [5456, 8, 8] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4).withAlias (.bin
    .add .W64 (.load 0 312 8) (.bin .mul .W64 (.bin .add .W64 (.load 0 48 8) (.lit 1)) (.lit 8))) 1 0).withAlias (.bin
    .add .W64 (.load 0 912 8) (.bin .mul .W64 (.bin .add .W64 (.load 0 48 8) (.lit 1)) (.lit 8))) 2 0
/-- Walk `w1825` from directive 1825, `movq $-1, 128(%rsp)`. -/
def S1825 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w1855` from directive 1855, `addq $16, %rsp`; regions 1 at `.bin .add .W64 (.load 0 1328 8) (.bin .mul
.W64 (.bin .add .W64 (.load 0 1336 8) (.bin .mul .W64 (.load 0 1336 8) (.lit 2))) (.lit 8))` -16. -/
def S1855 : SState := ((init [5456, 24] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 376)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.load 0 1328 8) (.bin .mul .W64 (.bin .add .W64 (.load 0 1336 8) (.bin .mul .W64 (.load 0 1336 8) (.lit 2)))
    (.lit 8))) 1 16
/-- Walk `w1872` from directive 1872, `movl $2, %edx`. -/
def S1872 : SState := (init [5456] [(.r13, .ptr 0 336), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1876` from directive 1876, `movq %r15, %rdi`. -/
def S1876 : SState := (init [5456] [(.r13, .ptr 0 336), (.rsp, .ptr 0 32)]).withAlign 0 4

sym_walk w1658 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1658 S1658
sym_walk w1692 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1692 S1692
sym_walk w1704 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1704 S1704
sym_walk w1707 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1707 S1707
sym_walk w1709 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1709 S1709
sym_walk w1713 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1713 S1713
sym_walk w1733 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1733 S1733
sym_walk w1740 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1740 S1740
sym_walk w1748 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1748 S1748
sym_walk w1753 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1753 S1753
sym_walk w1770 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1770 S1770
sym_walk w1785 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1785 S1785
sym_walk w1790 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1790 S1790
sym_walk w1808 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1808 S1808
sym_walk w1825 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1825 S1825
sym_walk w1855 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1855 S1855
sym_walk w1872 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1872 S1872
sym_walk w1876 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1876 S1876

theorem w1658_ok : (csOk w1658.S0 && keeps w1658.S0 [.r8, .r9, .r10, .r11] &&
    w1658.S0.reg .rax == some (.bin .add .W64 (.lit 64) (.reg .rax)) && w1658.S0.reg .rcx == some (.lit 72) &&
    w1658.S0.reg .rdx == some (.bin .xor .W64 (.load 1 48 8) (.load 0 640 8)) &&
    w1658.S0.reg .rsi == some (.bin .xor .W64 (.load 1 56 8) (.load 0 648 8)) &&
    w1658.S0.reg .rdi == some (.ptr 0 1304) && w1658.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w1658.S0.mem 0 616 8 == .bin .xor .W64 (.load 1 24 8) (.load 0 616 8) &&
    loadSym w1658.S0.mem 0 608 8 == .bin .xor .W64 (.load 1 16 8) (.load 0 608 8) &&
    loadSym w1658.S0.mem 0 600 8 == .bin .xor .W64 (.load 1 8 8) (.load 0 600 8) &&
    loadSym w1658.S0.mem 0 592 8 == .bin .xor .W64 (.load 1 0 8) (.load 0 592 8) &&
    loadSym w1658.S0.mem 0 648 8 == .bin .xor .W64 (.load 1 56 8) (.load 0 648 8) &&
    loadSym w1658.S0.mem 0 640 8 == .bin .xor .W64 (.load 1 48 8) (.load 0 640 8) &&
    loadSym w1658.S0.mem 0 632 8 == .bin .xor .W64 (.load 1 40 8) (.load 0 632 8) &&
    loadSym w1658.S0.mem 0 624 8 == .bin .xor .W64 (.load 1 32 8) (.load 0 624 8) &&
    loadSym w1658.S0.mem 0 280 8 == .bin .xor .W64 (.load 1 56 8) (.load 0 648 8) &&
    loadSym w1658.S0.mem 0 272 8 == .bin .xor .W64 (.load 1 48 8) (.load 0 640 8) &&
    loadSym w1658.S0.mem 0 264 8 == .bin .xor .W64 (.load 1 40 8) (.load 0 632 8) &&
    loadSym w1658.S0.mem 0 256 8 == .bin .xor .W64 (.load 1 32 8) (.load 0 624 8) &&
    loadSym w1658.S0.mem 0 248 8 == .bin .xor .W64 (.load 1 24 8) (.load 0 616 8) &&
    loadSym w1658.S0.mem 0 240 8 == .bin .xor .W64 (.load 1 16 8) (.load 0 608 8) &&
    loadSym w1658.S0.mem 0 232 8 == .bin .xor .W64 (.load 1 8 8) (.load 0 600 8) &&
    loadSym w1658.S0.mem 0 224 8 == .bin .xor .W64 (.load 1 0 8) (.load 0 592 8) &&
    loadSym w1658.S0.mem 0 1384 8 == .load 1 24 8 && loadSym w1658.S0.mem 0 1376 8 == .load 1 16 8 &&
    loadSym w1658.S0.mem 0 1368 8 == .load 1 8 8 && loadSym w1658.S0.mem 0 1360 8 == .load 1 0 8 &&
    loadSym w1658.S0.mem 0 1416 8 == .load 1 56 8 && loadSym w1658.S0.mem 0 1408 8 == .load 1 48 8 &&
    loadSym w1658.S0.mem 0 1400 8 == .load 1 40 8 && loadSym w1658.S0.mem 0 1392 8 == .load 1 32 8 &&
    loadSym w1658.S0.mem 0 1320 8 == .load 0 616 8 && loadSym w1658.S0.mem 0 1312 8 == .load 0 608 8 &&
    loadSym w1658.S0.mem 0 1304 8 == .load 0 600 8 && loadSym w1658.S0.mem 0 1296 8 == .load 0 592 8 &&
    loadSym w1658.S0.mem 0 1352 8 == .load 0 648 8 && loadSym w1658.S0.mem 0 1344 8 == .load 0 640 8 &&
    loadSym w1658.S0.mem 0 1336 8 == .load 0 632 8 && loadSym w1658.S0.mem 0 1328 8 == .load 0 624 8 &&
    writesWithin w1658.S0 [(0, 224, 288), (0, 592, 656), (0, 1296, 1424)] && w1658.S0.regions == [5456, 64] &&
    keeps w1658.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w1658.S1.reg .rax == some (.bin .add .W64 (.lit 64) (.reg .rax)) && w1658.S1.reg .rcx == some (.lit 72) &&
    w1658.S1.reg .rdx == some (.lit 4) && w1658.S1.reg .rsi == some (.ptr 0 1296) &&
    w1658.S1.reg .rdi == some (.load 0 136 8) && w1658.S1.reg .rsp == some (.ptr 0 24) &&
    w1658.S1.reg .r13 == some (.ptr 0 1296) && w1658.S1.reg .r15 == some (.load 0 136 8) &&
    loadSym w1658.S1.mem 0 24 8 == .retAddr &&
    loadSym w1658.S1.mem 0 1320 8 == .bin .xor .W64 (.load 1 24 8) (.load 0 616 8) &&
    loadSym w1658.S1.mem 0 1312 8 == .bin .xor .W64 (.load 1 16 8) (.load 0 608 8) &&
    loadSym w1658.S1.mem 0 1304 8 == .bin .xor .W64 (.load 1 8 8) (.load 0 600 8) &&
    loadSym w1658.S1.mem 0 1296 8 == .bin .xor .W64 (.load 1 0 8) (.load 0 592 8) &&
    loadSym w1658.S1.mem 0 1352 8 == .bin .xor .W64 (.load 1 56 8) (.load 0 648 8) &&
    loadSym w1658.S1.mem 0 1344 8 == .bin .xor .W64 (.load 1 48 8) (.load 0 640 8) &&
    loadSym w1658.S1.mem 0 1336 8 == .bin .xor .W64 (.load 1 40 8) (.load 0 632 8) &&
    loadSym w1658.S1.mem 0 1328 8 == .bin .xor .W64 (.load 1 32 8) (.load 0 624 8) &&
    loadSym w1658.S1.mem 0 40 8 == .reg .r13 &&
    loadSym w1658.S1.mem 0 616 8 == .bin .xor .W64 (.load 1 24 8) (.load 0 616 8) &&
    loadSym w1658.S1.mem 0 608 8 == .bin .xor .W64 (.load 1 16 8) (.load 0 608 8) &&
    loadSym w1658.S1.mem 0 600 8 == .bin .xor .W64 (.load 1 8 8) (.load 0 600 8) &&
    loadSym w1658.S1.mem 0 592 8 == .bin .xor .W64 (.load 1 0 8) (.load 0 592 8) &&
    loadSym w1658.S1.mem 0 648 8 == .bin .xor .W64 (.load 1 56 8) (.load 0 648 8) &&
    loadSym w1658.S1.mem 0 640 8 == .bin .xor .W64 (.load 1 48 8) (.load 0 640 8) &&
    loadSym w1658.S1.mem 0 632 8 == .bin .xor .W64 (.load 1 40 8) (.load 0 632 8) &&
    loadSym w1658.S1.mem 0 624 8 == .bin .xor .W64 (.load 1 32 8) (.load 0 624 8) &&
    loadSym w1658.S1.mem 0 280 8 == .bin .xor .W64 (.load 1 56 8) (.load 0 648 8) &&
    loadSym w1658.S1.mem 0 272 8 == .bin .xor .W64 (.load 1 48 8) (.load 0 640 8) &&
    loadSym w1658.S1.mem 0 264 8 == .bin .xor .W64 (.load 1 40 8) (.load 0 632 8) &&
    loadSym w1658.S1.mem 0 256 8 == .bin .xor .W64 (.load 1 32 8) (.load 0 624 8) &&
    loadSym w1658.S1.mem 0 248 8 == .bin .xor .W64 (.load 1 24 8) (.load 0 616 8) &&
    loadSym w1658.S1.mem 0 240 8 == .bin .xor .W64 (.load 1 16 8) (.load 0 608 8) &&
    loadSym w1658.S1.mem 0 232 8 == .bin .xor .W64 (.load 1 8 8) (.load 0 600 8) &&
    loadSym w1658.S1.mem 0 224 8 == .bin .xor .W64 (.load 1 0 8) (.load 0 592 8) &&
    loadSym w1658.S1.mem 0 1384 8 == .load 1 24 8 && loadSym w1658.S1.mem 0 1376 8 == .load 1 16 8 &&
    loadSym w1658.S1.mem 0 1368 8 == .load 1 8 8 && loadSym w1658.S1.mem 0 1360 8 == .load 1 0 8 &&
    loadSym w1658.S1.mem 0 1416 8 == .load 1 56 8 && loadSym w1658.S1.mem 0 1408 8 == .load 1 48 8 &&
    loadSym w1658.S1.mem 0 1400 8 == .load 1 40 8 && loadSym w1658.S1.mem 0 1392 8 == .load 1 32 8 &&
    writesWithin w1658.S1 [(0, 24, 32), (0, 40, 48), (0, 224, 288), (0, 592, 656), (0, 1296, 1424)] &&
    w1658.S1.regions == [5456, 64] && csOk w1658.S2 && keeps w1658.S2 [.r8, .r9, .r10, .r11] &&
    w1658.S2.reg .rax == some (.bin .add .W64 (.lit 64) (.reg .rax)) && w1658.S2.reg .rcx == some (.lit 72) &&
    w1658.S2.reg .rdx == some (.bin .xor .W64 (.load 1 48 8) (.load 0 640 8)) &&
    w1658.S2.reg .rsi == some (.bin .xor .W64 (.load 1 56 8) (.load 0 648 8)) &&
    w1658.S2.reg .rdi == some (.reg .r15) && w1658.S2.reg .rsp == some (.ptr 0 24) &&
    loadSym w1658.S2.mem 0 24 8 == .retAddr && loadSym w1658.S2.mem 0 40 8 == .reg .r13 &&
    loadSym w1658.S2.mem 0 616 8 == .bin .xor .W64 (.load 1 24 8) (.load 0 616 8) &&
    loadSym w1658.S2.mem 0 608 8 == .bin .xor .W64 (.load 1 16 8) (.load 0 608 8) &&
    loadSym w1658.S2.mem 0 600 8 == .bin .xor .W64 (.load 1 8 8) (.load 0 600 8) &&
    loadSym w1658.S2.mem 0 592 8 == .bin .xor .W64 (.load 1 0 8) (.load 0 592 8) &&
    loadSym w1658.S2.mem 0 648 8 == .bin .xor .W64 (.load 1 56 8) (.load 0 648 8) &&
    loadSym w1658.S2.mem 0 640 8 == .bin .xor .W64 (.load 1 48 8) (.load 0 640 8) &&
    loadSym w1658.S2.mem 0 632 8 == .bin .xor .W64 (.load 1 40 8) (.load 0 632 8) &&
    loadSym w1658.S2.mem 0 624 8 == .bin .xor .W64 (.load 1 32 8) (.load 0 624 8) &&
    loadSym w1658.S2.mem 0 280 8 == .bin .xor .W64 (.load 1 56 8) (.load 0 648 8) &&
    loadSym w1658.S2.mem 0 272 8 == .bin .xor .W64 (.load 1 48 8) (.load 0 640 8) &&
    loadSym w1658.S2.mem 0 264 8 == .bin .xor .W64 (.load 1 40 8) (.load 0 632 8) &&
    loadSym w1658.S2.mem 0 256 8 == .bin .xor .W64 (.load 1 32 8) (.load 0 624 8) &&
    loadSym w1658.S2.mem 0 248 8 == .bin .xor .W64 (.load 1 24 8) (.load 0 616 8) &&
    loadSym w1658.S2.mem 0 240 8 == .bin .xor .W64 (.load 1 16 8) (.load 0 608 8) &&
    loadSym w1658.S2.mem 0 232 8 == .bin .xor .W64 (.load 1 8 8) (.load 0 600 8) &&
    loadSym w1658.S2.mem 0 224 8 == .bin .xor .W64 (.load 1 0 8) (.load 0 592 8) &&
    loadSym w1658.S2.mem 0 1384 8 == .load 1 24 8 && loadSym w1658.S2.mem 0 1376 8 == .load 1 16 8 &&
    loadSym w1658.S2.mem 0 1368 8 == .load 1 8 8 && loadSym w1658.S2.mem 0 1360 8 == .load 1 0 8 &&
    loadSym w1658.S2.mem 0 1416 8 == .load 1 56 8 && loadSym w1658.S2.mem 0 1408 8 == .load 1 48 8 &&
    loadSym w1658.S2.mem 0 1400 8 == .load 1 40 8 && loadSym w1658.S2.mem 0 1392 8 == .load 1 32 8 &&
    loadSym w1658.S2.mem 0 1320 8 == .load 0 616 8 && loadSym w1658.S2.mem 0 1312 8 == .load 0 608 8 &&
    loadSym w1658.S2.mem 0 1304 8 == .load 0 600 8 && loadSym w1658.S2.mem 0 1296 8 == .load 0 592 8 &&
    loadSym w1658.S2.mem 0 1352 8 == .load 0 648 8 && loadSym w1658.S2.mem 0 1344 8 == .load 0 640 8 &&
    loadSym w1658.S2.mem 0 1336 8 == .load 0 632 8 && loadSym w1658.S2.mem 0 1328 8 == .load 0 624 8 &&
    writesWithin w1658.S2 [(0, 24, 32), (0, 40, 48), (0, 224, 288), (0, 592, 656), (0, 1296, 1424)] &&
    w1658.S2.regions == [5456, 64]) = true := by
  decide +kernel

theorem w1692_ok : (keeps w1692.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w1692.S0.reg .rdx == some (.lit 4) && w1692.S0.reg .rsi == some (.ptr 0 1296) &&
    w1692.S0.reg .rdi == some (.load 0 136 8) && w1692.S0.reg .rsp == some (.ptr 0 24) &&
    w1692.S0.reg .r13 == some (.ptr 0 1296) && w1692.S0.reg .r15 == some (.load 0 136 8) &&
    loadSym w1692.S0.mem 0 24 8 == .retAddr && loadSym w1692.S0.mem 0 1320 8 == .load 0 616 8 &&
    loadSym w1692.S0.mem 0 1312 8 == .load 0 608 8 && loadSym w1692.S0.mem 0 1304 8 == .load 0 600 8 &&
    loadSym w1692.S0.mem 0 1296 8 == .load 0 592 8 && loadSym w1692.S0.mem 0 1352 8 == .load 0 648 8 &&
    loadSym w1692.S0.mem 0 1344 8 == .load 0 640 8 && loadSym w1692.S0.mem 0 1336 8 == .load 0 632 8 &&
    loadSym w1692.S0.mem 0 1328 8 == .load 0 624 8 && writesWithin w1692.S0 [(0, 24, 32), (0, 1296, 1360)] &&
    w1692.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1704_ok : (keeps w1704.S0 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1704.S0.reg .rsi == some (.lit 7) && w1704.S0.reg .rdi == some (.reg .r15) &&
    w1704.S0.reg .rsp == some (.ptr 0 24) && w1704.S0.reg .r13 == some (.ptr 0 1296) &&
    loadSym w1704.S0.mem 0 24 8 == .retAddr && writesWithin w1704.S0 [(0, 24, 32)] &&
    w1704.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1707_ok : (keeps w1707.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1707.S0.reg .rdi == some (.reg .r15) && w1707.S0.reg .rsp == some (.ptr 0 24) &&
    w1707.S0.reg .r13 == some (.ptr 0 1296) && loadSym w1707.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1707.S0 [(0, 24, 32)] && w1707.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1709_ok : (keeps w1709.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1709.S0.reg .rbx == some (.reg .rax) && w1709.S0.reg .rdi == some (.reg .r15) &&
    w1709.S0.reg .rsp == some (.ptr 0 24) && w1709.S0.reg .r13 == some (.ptr 0 1296) &&
    w1709.S0.reg .r14 == some (.reg .rdx) && loadSym w1709.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1709.S0 [(0, 24, 32)] && w1709.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1713_ok : (keeps w1713.S0 [.rbx, .rcx, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w1713.S0.reg .rax == some (.load 0 368 8) && w1713.S0.reg .rdx == some (.ptr 0 592) &&
    w1713.S0.reg .rsi == some (.ptr 0 1296) && w1713.S0.reg .rdi == some (.ptr 0 224) &&
    w1713.S0.reg .rbp == some (.ptr 0 376) && w1713.S0.reg .rsp == some (.ptr 0 24) &&
    w1713.S0.reg .r12 == some (.lit 0) && w1713.S0.reg .r13 == some (.ptr 0 1296) &&
    loadSym w1713.S0.mem 0 24 8 == .retAddr && loadSym w1713.S0.mem 0 360 8 == .lit 0 &&
    loadSym w1713.S0.mem 0 352 8 == .lit 0 && loadSym w1713.S0.mem 0 368 8 == .lit 0 &&
    loadSym w1713.S0.mem 0 344 8 == .lit 8 && loadSym w1713.S0.mem 0 336 8 == .lit 0 &&
    loadSym w1713.S0.mem 0 1320 8 == .load 0 360 8 && loadSym w1713.S0.mem 0 1312 8 == .load 0 352 8 &&
    loadSym w1713.S0.mem 0 1304 8 == .load 0 344 8 && loadSym w1713.S0.mem 0 1296 8 == .load 0 336 8 &&
    loadSym w1713.S0.mem 0 1328 8 == .load 0 368 8 && loadSym w1713.S0.mem 0 616 8 == .reg .rdx &&
    loadSym w1713.S0.mem 0 608 8 == .reg .rax && loadSym w1713.S0.mem 0 600 8 == .reg .r14 &&
    loadSym w1713.S0.mem 0 592 8 == .reg .rbx &&
    writesWithin w1713.S0 [(0, 24, 32), (0, 336, 376), (0, 592, 624), (0, 1296, 1336)] &&
    w1713.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1733_ok : (keeps w1733.S0 [.rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1733.S0.reg .rax == some (.load 0 256 8) && w1733.S0.reg .rdi == some (.ptr 0 1296) &&
    w1733.S0.reg .rbp == some (.ptr 0 376) && w1733.S0.reg .rsp == some (.ptr 0 24) &&
    w1733.S0.reg .r13 == some (.ptr 0 1296) && loadSym w1733.S0.mem 0 24 8 == .retAddr &&
    loadSym w1733.S0.mem 0 360 8 == .load 0 248 8 && loadSym w1733.S0.mem 0 352 8 == .load 0 240 8 &&
    loadSym w1733.S0.mem 0 344 8 == .load 0 232 8 && loadSym w1733.S0.mem 0 336 8 == .load 0 224 8 &&
    loadSym w1733.S0.mem 0 368 8 == .load 0 256 8 && writesWithin w1733.S0 [(0, 24, 32), (0, 336, 376)] &&
    w1733.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1740_ok : (keeps w1740.S0 [.rax, .rbx, .r10, .r11, .r12, .r14] &&
    w1740.S0.reg .rcx == some (.load 0 408 8) && w1740.S0.reg .rdx == some (.load 0 392 8) &&
    w1740.S0.reg .rsi == some (.load 0 384 8) && w1740.S0.reg .rdi == some (.ptr 0 1296) &&
    w1740.S0.reg .rbp == some (.ptr 0 376) && w1740.S0.reg .rsp == some (.ptr 0 24) &&
    w1740.S0.reg .r8 == some (.reg .rbx) && w1740.S0.reg .r9 == some (.reg .r14) &&
    w1740.S0.reg .r13 == some (.ptr 0 1296) && w1740.S0.reg .r15 == some (.load 0 384 8) &&
    loadSym w1740.S0.mem 0 24 8 == .retAddr && writesWithin w1740.S0 [(0, 24, 32)] &&
    w1740.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1748_ok : (keeps w1748.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1748.S0.reg .rax == some (.load 0 1312 8) && w1748.S0.reg .rbp == some (.ptr 0 376) &&
    w1748.S0.reg .rsp == some (.ptr 0 32) && w1748.S0.reg .r13 == some (.bin .add .W64 (.load 0 40 8) (.lit 1)) &&
    loadSym w1748.S0.mem 0 384 8 == .load 0 1304 8 && loadSym w1748.S0.mem 0 376 8 == .load 0 1296 8 &&
    loadSym w1748.S0.mem 0 392 8 == .load 0 1312 8 && writesWithin w1748.S0 [(0, 376, 400)] &&
    w1748.S0.regions == [5456] && keeps w1748.S1 [.rcx, .rdx, .r8, .r9, .r10, .r11, .r12] &&
    w1748.S1.reg .rax == some (.load 0 1312 8) && w1748.S1.reg .rbx == some (.load 0 400 8) &&
    w1748.S1.reg .rsi == some (.load 0 368 8) && w1748.S1.reg .rdi == some (.load 0 352 8) &&
    w1748.S1.reg .rbp == some (.load 0 1312 8) && w1748.S1.reg .rsp == some (.ptr 0 24) &&
    w1748.S1.reg .r13 == some (.lit 9223372036854775800) && w1748.S1.reg .r14 == some (.load 0 360 8) &&
    w1748.S1.reg .r15 == some (.load 0 352 8) && loadSym w1748.S1.mem 0 24 8 == .retAddr &&
    loadSym w1748.S1.mem 0 384 8 == .load 0 1304 8 && loadSym w1748.S1.mem 0 376 8 == .load 0 1296 8 &&
    loadSym w1748.S1.mem 0 392 8 == .load 0 1312 8 && writesWithin w1748.S1 [(0, 24, 32), (0, 376, 400)] &&
    w1748.S1.regions == [5456] &&
    keeps w1748.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1748.S2.reg .rdi == some (.reg .r15) && w1748.S2.reg .rbp == some (.ptr 0 376) &&
    w1748.S2.reg .rsp == some (.ptr 0 24) && w1748.S2.reg .r13 == some (.load 0 40 8) &&
    loadSym w1748.S2.mem 0 24 8 == .retAddr && writesWithin w1748.S2 [(0, 24, 32)] &&
    w1748.S2.regions == [5456]) = true := by
  decide +kernel

theorem w1753_ok : (keeps w1753.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1753.S0.reg .rax == some (.load 0 1312 8) && w1753.S0.reg .rbp == some (.ptr 0 376) &&
    w1753.S0.reg .rsp == some (.ptr 0 32) && w1753.S0.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    loadSym w1753.S0.mem 0 384 8 == .load 0 1304 8 && loadSym w1753.S0.mem 0 376 8 == .load 0 1296 8 &&
    loadSym w1753.S0.mem 0 392 8 == .load 0 1312 8 && writesWithin w1753.S0 [(0, 376, 400)] &&
    w1753.S0.regions == [5456] && keeps w1753.S1 [.rcx, .rdx, .r8, .r9, .r10, .r11, .r12] &&
    w1753.S1.reg .rax == some (.load 0 1312 8) && w1753.S1.reg .rbx == some (.load 0 400 8) &&
    w1753.S1.reg .rsi == some (.load 0 368 8) && w1753.S1.reg .rdi == some (.load 0 352 8) &&
    w1753.S1.reg .rbp == some (.load 0 1312 8) && w1753.S1.reg .rsp == some (.ptr 0 24) &&
    w1753.S1.reg .r13 == some (.lit 9223372036854775800) && w1753.S1.reg .r14 == some (.load 0 360 8) &&
    w1753.S1.reg .r15 == some (.load 0 352 8) && loadSym w1753.S1.mem 0 24 8 == .retAddr &&
    loadSym w1753.S1.mem 0 384 8 == .load 0 1304 8 && loadSym w1753.S1.mem 0 376 8 == .load 0 1296 8 &&
    loadSym w1753.S1.mem 0 392 8 == .load 0 1312 8 && writesWithin w1753.S1 [(0, 24, 32), (0, 376, 400)] &&
    w1753.S1.regions == [5456]) = true := by
  decide +kernel

theorem w1770_ok : (csOk w1770.S0 && keeps w1770.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1770.S0.reg .rsp == some (.ptr 0 32) && w1770.S0.mem == [] && w1770.S0.regions == [5456] &&
    keeps w1770.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13] &&
    w1770.S1.reg .rbx == some (.load 0 48 8) && w1770.S1.reg .rbp == some (.ptr 0 376) &&
    w1770.S1.reg .rsp == some (.ptr 0 32) &&
    w1770.S1.reg .r12 == some (.ite (.cmp .ult .W64 (.reg .rbx) (.reg .rbp)) (.reg .rbx) (.reg .rbp)) &&
    w1770.S1.reg .r14 == some (.load 0 384 8) && w1770.S1.reg .r15 == some (.load 0 136 8) &&
    loadSym w1770.S1.mem 0 96 8 == .load 0 384 8 && loadSym w1770.S1.mem 0 80 8 == .load 0 376 8 &&
    loadSym w1770.S1.mem 0 72 8 == .load 0 344 8 && loadSym w1770.S1.mem 0 104 8 == .load 0 336 8 &&
    loadSym w1770.S1.mem 0 88 8 == .ite (.cmp .ult .W64 (.reg .r14) (.reg .r15)) (.reg .r14) (.reg .r15) &&
    writesWithin w1770.S1 [(0, 72, 112)] && w1770.S1.regions == [5456] &&
    keeps w1770.S2 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13] &&
    w1770.S2.reg .rbx == some (.load 0 48 8) && w1770.S2.reg .rcx == some (.load 0 704 8) &&
    w1770.S2.reg .rbp == some (.ptr 0 376) && w1770.S2.reg .rsp == some (.ptr 0 32) &&
    w1770.S2.reg .r12 == some (.ite (.cmp .ult .W64 (.reg .rbx) (.reg .rbp)) (.reg .rbx) (.reg .rbp)) &&
    w1770.S2.reg .r14 == some (.load 0 384 8) && w1770.S2.reg .r15 == some (.load 0 136 8) &&
    loadSym w1770.S2.mem 0 96 8 == .load 0 384 8 && loadSym w1770.S2.mem 0 80 8 == .load 0 376 8 &&
    loadSym w1770.S2.mem 0 72 8 == .load 0 344 8 && loadSym w1770.S2.mem 0 104 8 == .load 0 336 8 &&
    loadSym w1770.S2.mem 0 88 8 == .ite (.cmp .ult .W64 (.reg .r14) (.reg .r15)) (.reg .r14) (.reg .r15) &&
    writesWithin w1770.S2 [(0, 72, 112)] && w1770.S2.regions == [5456] &&
    keeps w1770.S3 [.rsi, .rdi, .r8, .r9, .r10, .r11, .r13] && w1770.S3.reg .rax == some (.load 0 672 8) &&
    w1770.S3.reg .rbx == some (.load 0 48 8) && w1770.S3.reg .rcx == some (.load 0 704 8) &&
    w1770.S3.reg .rdx == some (.lit 0) && w1770.S3.reg .rbp == some (.ptr 0 376) &&
    w1770.S3.reg .rsp == some (.ptr 0 32) &&
    w1770.S3.reg .r12 == some (.ite (.cmp .ult .W64 (.reg .rbx) (.reg .rbp)) (.reg .rbx) (.reg .rbp)) &&
    w1770.S3.reg .r14 == some (.load 0 384 8) && w1770.S3.reg .r15 == some (.load 0 136 8) &&
    loadSym w1770.S3.mem 0 96 8 == .load 0 384 8 && loadSym w1770.S3.mem 0 80 8 == .load 0 376 8 &&
    loadSym w1770.S3.mem 0 72 8 == .load 0 344 8 && loadSym w1770.S3.mem 0 104 8 == .load 0 336 8 &&
    loadSym w1770.S3.mem 0 88 8 == .ite (.cmp .ult .W64 (.reg .r14) (.reg .r15)) (.reg .r14) (.reg .r15) &&
    writesWithin w1770.S3 [(0, 72, 112)] && w1770.S3.regions == [5456] &&
    keeps w1770.S4 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13] &&
    w1770.S4.reg .rbx == some (.load 0 376 8) && w1770.S4.reg .rdi == some (.load 0 96 8) &&
    w1770.S4.reg .rbp == some (.ite (.cmp .ult .W64 (.reg .rbx) (.reg .rbp)) (.reg .rbx) (.reg .rbp)) &&
    w1770.S4.reg .rsp == some (.ptr 0 24) && w1770.S4.reg .r12 == some (.load 0 344 8) &&
    w1770.S4.reg .r14 == some (.load 0 384 8) && w1770.S4.reg .r15 == some (.load 0 336 8) &&
    loadSym w1770.S4.mem 0 24 8 == .retAddr &&
    loadSym w1770.S4.mem 0 88 8 == .ite (.cmp .ult .W64 (.reg .r14) (.reg .r15)) (.reg .r14) (.reg .r15) &&
    writesWithin w1770.S4 [(0, 24, 32), (0, 88, 96)] && w1770.S4.regions == [5456] &&
    keeps w1770.S5 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13] &&
    w1770.S5.reg .rbx == some (.load 0 376 8) && w1770.S5.reg .rdi == some (.load 0 72 8) &&
    w1770.S5.reg .rbp == some (.ite (.cmp .ult .W64 (.reg .rbx) (.reg .rbp)) (.reg .rbx) (.reg .rbp)) &&
    w1770.S5.reg .rsp == some (.ptr 0 24) && w1770.S5.reg .r12 == some (.load 0 344 8) &&
    w1770.S5.reg .r14 == some (.load 0 384 8) && w1770.S5.reg .r15 == some (.load 0 336 8) &&
    loadSym w1770.S5.mem 0 24 8 == .retAddr &&
    loadSym w1770.S5.mem 0 88 8 == .ite (.cmp .ult .W64 (.reg .r14) (.reg .r15)) (.reg .r14) (.reg .r15) &&
    writesWithin w1770.S5 [(0, 24, 32), (0, 88, 96)] && w1770.S5.regions == [5456]) = true := by
  decide +kernel

theorem w1785_ok : (keeps w1785.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1785.S0.reg .rbx == some (.load 0 48 8) && w1785.S0.reg .rbp == some (.ptr 0 376) &&
    w1785.S0.reg .rsp == some (.ptr 0 32) && w1785.S0.reg .r12 == some (.reg .rbp) &&
    w1785.S0.reg .r15 == some (.load 0 136 8) && loadSym w1785.S0.mem 0 96 8 == .reg .r14 &&
    loadSym w1785.S0.mem 0 80 8 == .reg .rbx && loadSym w1785.S0.mem 0 72 8 == .reg .r12 &&
    loadSym w1785.S0.mem 0 104 8 == .reg .r15 && writesWithin w1785.S0 [(0, 72, 88), (0, 96, 112)] &&
    w1785.S0.regions == [5456] && keeps w1785.S1 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1785.S1.reg .rbx == some (.load 0 48 8) && w1785.S1.reg .rcx == some (.load 0 704 8) &&
    w1785.S1.reg .rbp == some (.ptr 0 376) && w1785.S1.reg .rsp == some (.ptr 0 32) &&
    w1785.S1.reg .r12 == some (.reg .rbp) && w1785.S1.reg .r15 == some (.load 0 136 8) &&
    loadSym w1785.S1.mem 0 96 8 == .reg .r14 && loadSym w1785.S1.mem 0 80 8 == .reg .rbx &&
    loadSym w1785.S1.mem 0 72 8 == .reg .r12 && loadSym w1785.S1.mem 0 104 8 == .reg .r15 &&
    writesWithin w1785.S1 [(0, 72, 88), (0, 96, 112)] && w1785.S1.regions == [5456] &&
    keeps w1785.S2 [.rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14] && w1785.S2.reg .rax == some (.load 0 672 8) &&
    w1785.S2.reg .rbx == some (.load 0 48 8) && w1785.S2.reg .rcx == some (.load 0 704 8) &&
    w1785.S2.reg .rdx == some (.lit 0) && w1785.S2.reg .rbp == some (.ptr 0 376) &&
    w1785.S2.reg .rsp == some (.ptr 0 32) && w1785.S2.reg .r12 == some (.reg .rbp) &&
    w1785.S2.reg .r15 == some (.load 0 136 8) && loadSym w1785.S2.mem 0 96 8 == .reg .r14 &&
    loadSym w1785.S2.mem 0 80 8 == .reg .rbx && loadSym w1785.S2.mem 0 72 8 == .reg .r12 &&
    loadSym w1785.S2.mem 0 104 8 == .reg .r15 && writesWithin w1785.S2 [(0, 72, 88), (0, 96, 112)] &&
    w1785.S2.regions == [5456] && csOk w1785.S3 && keeps w1785.S3 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w1785.S3.reg .rdi == some (.load 0 96 8) && w1785.S3.reg .rsp == some (.ptr 0 24) &&
    loadSym w1785.S3.mem 0 24 8 == .retAddr && writesWithin w1785.S3 [(0, 24, 32)] &&
    w1785.S3.regions == [5456]) = true := by
  decide +kernel

theorem w1790_ok : (keeps w1790.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1790.S0.reg .rbx == some (.load 0 48 8) && w1790.S0.reg .rbp == some (.ptr 0 376) &&
    w1790.S0.reg .rsp == some (.ptr 0 32) && w1790.S0.reg .r12 == some (.reg .rbp) &&
    w1790.S0.reg .r15 == some (.load 0 136 8) && loadSym w1790.S0.mem 0 96 8 == .reg .r14 &&
    loadSym w1790.S0.mem 0 80 8 == .reg .rbx && loadSym w1790.S0.mem 0 72 8 == .reg .r12 &&
    loadSym w1790.S0.mem 0 104 8 == .reg .r15 && writesWithin w1790.S0 [(0, 72, 88), (0, 96, 112)] &&
    w1790.S0.regions == [5456] && keeps w1790.S1 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1790.S1.reg .rbx == some (.load 0 48 8) && w1790.S1.reg .rcx == some (.load 0 704 8) &&
    w1790.S1.reg .rbp == some (.ptr 0 376) && w1790.S1.reg .rsp == some (.ptr 0 32) &&
    w1790.S1.reg .r12 == some (.reg .rbp) && w1790.S1.reg .r15 == some (.load 0 136 8) &&
    loadSym w1790.S1.mem 0 96 8 == .reg .r14 && loadSym w1790.S1.mem 0 80 8 == .reg .rbx &&
    loadSym w1790.S1.mem 0 72 8 == .reg .r12 && loadSym w1790.S1.mem 0 104 8 == .reg .r15 &&
    writesWithin w1790.S1 [(0, 72, 88), (0, 96, 112)] && w1790.S1.regions == [5456] &&
    keeps w1790.S2 [.rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14] && w1790.S2.reg .rax == some (.load 0 672 8) &&
    w1790.S2.reg .rbx == some (.load 0 48 8) && w1790.S2.reg .rcx == some (.load 0 704 8) &&
    w1790.S2.reg .rdx == some (.lit 0) && w1790.S2.reg .rbp == some (.ptr 0 376) &&
    w1790.S2.reg .rsp == some (.ptr 0 32) && w1790.S2.reg .r12 == some (.reg .rbp) &&
    w1790.S2.reg .r15 == some (.load 0 136 8) && loadSym w1790.S2.mem 0 96 8 == .reg .r14 &&
    loadSym w1790.S2.mem 0 80 8 == .reg .rbx && loadSym w1790.S2.mem 0 72 8 == .reg .r12 &&
    loadSym w1790.S2.mem 0 104 8 == .reg .r15 && writesWithin w1790.S2 [(0, 72, 88), (0, 96, 112)] &&
    w1790.S2.regions == [5456]) = true := by
  decide +kernel

theorem w1808_ok : (keeps w1808.S0 [.rdx, .rsi, .rdi, .r8, .r10, .r11, .r13, .r14, .r15] &&
    w1808.S0.reg .rax == some (.bin .add .W64 (.reg .r13) (.lit 8)) &&
w1808.S0.reg .rbx == some (.bin .sub .W64 (.load 0 88 8) (.bin .shr .W64 (.bin .add .W64 (.reg .r13) (.lit 8)) (.un
      .lzcnt .W64 (.reg .r12)))) && w1808.S0.reg .rcx == some (.un .lzcnt .W64 (.reg .r12)) &&
    w1808.S0.reg .rbp == some (.ptr 0 376) && w1808.S0.reg .rsp == some (.ptr 0 32) &&
    w1808.S0.reg .r9 == some (.bin .xor .W64 (.un .lzcnt .W64 (.reg .r12)) (.lit 63)) &&
    w1808.S0.reg .r12 == some (.bin .shr .W64 (.bin .add .W64 (.reg .r13) (.lit 8)) (.un .lzcnt .W64 (.reg .r12))) &&
    loadSym w1808.S0.mem 0 152 8 == .un .lzcnt .W64 (.reg .r12) &&
    loadSym w1808.S0.mem 0 128 8 == .bin .xor .W64 (.un .lzcnt .W64 (.reg .r12)) (.lit 63) &&
    loadSym w1808.S0.mem 0 120 8 == .reg .r12 &&
    loadSym w1808.S0.mem 0 216 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w1808.S0.mem 0 40 8 == .reg .rax &&
    writesWithin w1808.S0 [(0, 40, 48), (0, 120, 136), (0, 152, 160), (0, 216, 224)] &&
    w1808.S0.regions == [5456, 8, 8] && keeps w1808.S1 [.rsi, .rdi, .r8, .r10, .r11, .r13, .r14, .r15] &&
    w1808.S1.reg .rax == some (.load 0 48 8) &&
w1808.S1.reg .rbx == some (.bin .sub .W64 (.load 0 88 8) (.bin .shr .W64 (.bin .add .W64 (.reg .r13) (.lit 8)) (.un
      .lzcnt .W64 (.reg .r12)))) && w1808.S1.reg .rcx == some (.un .lzcnt .W64 (.reg .r12)) &&
    w1808.S1.reg .rdx == some (.bin .add .W64 (.load 0 48 8) (.lit 1)) && w1808.S1.reg .rbp == some (.ptr 0 376) &&
    w1808.S1.reg .rsp == some (.ptr 0 32) &&
    w1808.S1.reg .r9 == some (.bin .xor .W64 (.un .lzcnt .W64 (.reg .r12)) (.lit 63)) &&
    w1808.S1.reg .r12 == some (.bin .shr .W64 (.bin .add .W64 (.reg .r13) (.lit 8)) (.un .lzcnt .W64 (.reg .r12))) &&
    loadSym w1808.S1.mem 0 152 8 == .un .lzcnt .W64 (.reg .r12) &&
    loadSym w1808.S1.mem 0 128 8 == .bin .xor .W64 (.un .lzcnt .W64 (.reg .r12)) (.lit 63) &&
    loadSym w1808.S1.mem 0 120 8 == .reg .r12 &&
    loadSym w1808.S1.mem 0 216 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w1808.S1.mem 0 40 8 == .reg .rax &&
    writesWithin w1808.S1 [(0, 40, 48), (0, 120, 136), (0, 152, 160), (0, 216, 224)] &&
    w1808.S1.regions == [5456, 8, 8] && keeps w1808.S2 [.rsi, .rdi, .r8, .r10, .r11, .r13, .r14, .r15] &&
    w1808.S2.reg .rax == some (.load 0 48 8) &&
w1808.S2.reg .rbx == some (.bin .sub .W64 (.load 0 88 8) (.bin .shr .W64 (.bin .add .W64 (.reg .r13) (.lit 8)) (.un
      .lzcnt .W64 (.reg .r12)))) && w1808.S2.reg .rcx == some (.un .lzcnt .W64 (.reg .r12)) &&
    w1808.S2.reg .rdx == some (.bin .add .W64 (.load 0 48 8) (.lit 1)) && w1808.S2.reg .rbp == some (.ptr 0 376) &&
    w1808.S2.reg .rsp == some (.ptr 0 32) &&
    w1808.S2.reg .r9 == some (.bin .xor .W64 (.un .lzcnt .W64 (.reg .r12)) (.lit 63)) &&
    w1808.S2.reg .r12 == some (.bin .shr .W64 (.bin .add .W64 (.reg .r13) (.lit 8)) (.un .lzcnt .W64 (.reg .r12))) &&
    loadSym w1808.S2.mem 0 152 8 == .un .lzcnt .W64 (.reg .r12) &&
    loadSym w1808.S2.mem 0 128 8 == .bin .xor .W64 (.un .lzcnt .W64 (.reg .r12)) (.lit 63) &&
    loadSym w1808.S2.mem 0 120 8 == .reg .r12 &&
    loadSym w1808.S2.mem 0 216 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w1808.S2.mem 0 40 8 == .reg .rax &&
    writesWithin w1808.S2 [(0, 40, 48), (0, 120, 136), (0, 152, 160), (0, 216, 224)] &&
    w1808.S2.regions == [5456, 8, 8] && keeps w1808.S3 [.r11, .r13, .r14, .r15] &&
    w1808.S3.reg .rax == some (.load 1 0 8) &&
w1808.S3.reg .rbx == some (.bin .sub .W64 (.load 0 88 8) (.bin .shr .W64 (.bin .add .W64 (.reg .r13) (.lit 8)) (.un
      .lzcnt .W64 (.reg .r12)))) && w1808.S3.reg .rcx == some (.bin .shl .W64 (.lit 2) (.load 1 0 8)) &&
    w1808.S3.reg .rsi == some (.load 0 72 8) && w1808.S3.reg .rdi == some (.ptr 0 1296) &&
    w1808.S3.reg .rbp == some (.ptr 0 376) && w1808.S3.reg .rsp == some (.ptr 0 8) &&
    w1808.S3.reg .r8 == some (.bin .shl .W64 (.lit 2) (.load 1 0 8)) &&
w1808.S3.reg .r9 == some (.bin .add .W64 (.load 2 0 8) (.bin .sub .W64 (.bin .xor .W64 (.un .lzcnt .W64 (.reg .r12))
      (.lit 63)) (.load 1 0 8))) && w1808.S3.reg .r10 == some (.load 2 0 8) &&
    w1808.S3.reg .r12 == some (.bin .shr .W64 (.bin .add .W64 (.reg .r13) (.lit 8)) (.un .lzcnt .W64 (.reg .r12))) &&
    loadSym w1808.S3.mem 0 8 8 == .retAddr && loadSym w1808.S3.mem 0 16 8 == .load 2 0 8 &&
    loadSym w1808.S3.mem 0 24 8 == .lit 0 && loadSym w1808.S3.mem 0 152 8 == .un .lzcnt .W64 (.reg .r12) &&
    loadSym w1808.S3.mem 0 128 8 == .bin .xor .W64 (.un .lzcnt .W64 (.reg .r12)) (.lit 63) &&
    loadSym w1808.S3.mem 0 120 8 == .reg .r12 &&
    loadSym w1808.S3.mem 0 216 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w1808.S3.mem 0 40 8 == .reg .rax &&
    writesWithin w1808.S3 [(0, 8, 32), (0, 40, 48), (0, 120, 136), (0, 152, 160), (0, 216, 224)] &&
    w1808.S3.regions == [5456, 8, 8] && keeps w1808.S4 [.rbx, .r8, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1808.S4.reg .rax == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w1808.S4.reg .rcx == some (.un .lzcnt .W64 (.reg .r12)) && w1808.S4.reg .rdx == some (.load 0 88 8) &&
    w1808.S4.reg .rsi == some (.load 0 72 8) && w1808.S4.reg .rdi == some (.reg .r15) &&
    w1808.S4.reg .rbp == some (.ptr 0 376) && w1808.S4.reg .rsp == some (.ptr 0 24) &&
    w1808.S4.reg .r9 == some (.bin .xor .W64 (.un .lzcnt .W64 (.reg .r12)) (.lit 63)) &&
    loadSym w1808.S4.mem 0 24 8 == .retAddr && loadSym w1808.S4.mem 0 152 8 == .un .lzcnt .W64 (.reg .r12) &&
    loadSym w1808.S4.mem 0 128 8 == .bin .xor .W64 (.un .lzcnt .W64 (.reg .r12)) (.lit 63) &&
    loadSym w1808.S4.mem 0 120 8 == .reg .r12 &&
    loadSym w1808.S4.mem 0 216 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w1808.S4.mem 0 40 8 == .reg .rax &&
    writesWithin w1808.S4 [(0, 24, 32), (0, 40, 48), (0, 120, 136), (0, 152, 160), (0, 216, 224)] &&
    w1808.S4.regions == [5456, 8, 8]) = true := by
  decide +kernel

theorem w1825_ok : (keeps w1825.S0 [.rax, .rbx, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1825.S0.reg .rsi == some (.lit 17) && w1825.S0.reg .rdi == some (.reg .r15) &&
    w1825.S0.reg .rbp == some (.ptr 0 376) && w1825.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w1825.S0.mem 0 24 8 == .retAddr && loadSym w1825.S0.mem 0 160 8 == .lit 18446744073709551615 &&
    writesWithin w1825.S0 [(0, 24, 32), (0, 160, 168)] && w1825.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1855_ok : (keeps w1855.S0 [.rax, .rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1855.S0.reg .rcx == some (.load 0 1336 8) && w1855.S0.reg .rbp == some (.ptr 0 376) &&
    w1855.S0.reg .rsp == some (.ptr 0 32) && w1855.S0.mem == [] && w1855.S0.regions == [5456, 24] &&
    keeps w1855.S1 [.rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1855.S1.reg .rax == some (.load 0 1328 8) &&
    w1855.S1.reg .rcx == some (.bin .add .W64 (.load 0 1336 8) (.bin .mul .W64 (.load 0 1336 8) (.lit 2))) &&
    w1855.S1.reg .rbp == some (.ptr 0 376) && w1855.S1.reg .rsp == some (.ptr 0 32) && w1855.S1.mem == [] &&
    w1855.S1.regions == [5456, 24] && keeps w1855.S2 [.rbx, .rdx, .r8, .r9, .r10, .r11, .r12, .r15] &&
w1855.S2.reg .rax == some (.bin .add .W64 (.load 0 1328 8) (.bin .mul .W64 (.bin .add .W64 (.load 0 1336 8) (.bin .mul
      .W64 (.load 0 1336 8) (.lit 2))) (.lit 8))) &&
    w1855.S2.reg .rcx == some (.bin .add .W64 (.load 0 1336 8) (.bin .mul .W64 (.load 0 1336 8) (.lit 2))) &&
    w1855.S2.reg .rsi == some (.load 1 0 8) && w1855.S2.reg .rdi == some (.ptr 0 336) &&
    w1855.S2.reg .rbp == some (.reg .r13) && w1855.S2.reg .rsp == some (.ptr 0 24) &&
    w1855.S2.reg .r13 == some (.ptr 0 336) &&
    w1855.S2.reg .r14 == some (.bin .add .W64 (.load 0 72 8) (.bin .shl .W64 (.reg .r12) (.lit 4))) &&
    loadSym w1855.S2.mem 0 24 8 == .retAddr && writesWithin w1855.S2 [(0, 24, 32)] &&
    w1855.S2.regions == [5456, 24]) = true := by
  decide +kernel

theorem w1872_ok : (keeps w1872.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1872.S0.reg .rdx == some (.lit 2) && w1872.S0.reg .rsi == some (.ptr 0 336) &&
    w1872.S0.reg .rdi == some (.reg .r15) && w1872.S0.reg .rsp == some (.ptr 0 24) &&
    w1872.S0.reg .r13 == some (.ptr 0 336) && loadSym w1872.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1872.S0 [(0, 24, 32)] && w1872.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1876_ok : (keeps w1876.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1876.S0.reg .rdx == some (.reg .rbx) && w1876.S0.reg .rsi == some (.reg .r14) &&
    w1876.S0.reg .rdi == some (.reg .r15) && w1876.S0.reg .rsp == some (.ptr 0 24) &&
    w1876.S0.reg .r13 == some (.ptr 0 336) && loadSym w1876.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1876.S0 [(0, 24, 32)] && w1876.S0.regions == [5456]) = true := by
  decide +kernel

end

end X86.Pilot.StackOpenWalksW10
