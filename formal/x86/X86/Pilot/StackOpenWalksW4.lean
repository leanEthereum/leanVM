module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym

/-!
# `stack_open::open`: the walks from directives 700 to 879

From `scripts/walkgen.py Stack_open_open` (its draft's walks starting in this range, the cuts of the whole function).
Region 0 is the stack, 5456 bytes up to the return address's end (the body's RSP, `B m`, at 32), each walk's decided
check (`wI_ok`) its leaves' registers, writes and regions.
-/

namespace X86.Pilot.StackOpenWalksW4

open X86.Sym X86.Code.F.Stack_open_open

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w700` from directive 700, `.LStack_open_open_102:`; regions 1 at `.bin .add .W64 (.load 0 392 8) (.bin
.mul .W64 (.reg .r14) (.lit 88))`, 2 at `.load 0 184 8`, 3 at `.load 0 312 8`. -/
def S700 : SState := ((((init [5456, 88, 16, 8] [(.r13, .ptr 0 720), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias
    (.bin .add .W64 (.load 0 392 8) (.bin .mul .W64 (.reg .r14) (.lit 88))) 1 0).withAlias (.load 0 184 8) 2
    0).withAlias (.load 0 312 8) 3 0
/-- Walk `w723` from directive 723, `.LStack_open_open_104:`; regions 1 at `.load 0 184 8`, 2 at `.load 0 312 8`. -/
def S723 : SState := (((init [5456, 16, 8] [(.r13, .ptr 0 720), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0
    184 8) 1 0).withAlias (.load 0 312 8) 2 0
/-- Walk `w798` from directive 798, `.LStack_open_open_74:`. -/
def S798 : SState := (init [5456] [(.r12, .ptr 0 336), (.r14, .ptr 0 872), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w808` from directive 808, `movq %rax, %r13`. -/
def S808 : SState := (init [5456] [(.r12, .ptr 0 336), (.r14, .ptr 0 872), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w825` from directive 825, `movq %r13, %rsi`. -/
def S825 : SState := (init [5456] [(.r12, .ptr 0 336), (.r14, .ptr 0 1296), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w829` from directive 829, `cmpq $0, 816(%rsp)`. -/
def S829 : SState := (init [5456] [(.r12, .ptr 0 336), (.r14, .ptr 0 1296), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w833` from directive 833, `.LStack_open_open_77:`. -/
def S833 : SState := (init [5456] [(.r12, .ptr 0 336), (.r14, .ptr 0 1296), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w852` from directive 852, `movq %rax, %rsi`. -/
def S852 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w856` from directive 856, `cmpq %rax, %rsi`. -/
def S856 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w871` from directive 871, `.LStack_open_open_82:`. -/
def S871 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w879` from directive 879, `movl $1, %ecx`. -/
def S879 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4

sym_walk w700 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 700 S700
sym_walk w723 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 723 S723
sym_walk w798 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 798 S798
sym_walk w808 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 808 S808
sym_walk w825 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 825 S825
sym_walk w829 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 829 S829
sym_walk w833 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 833 S833
sym_walk w852 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 852 S852
sym_walk w856 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 856 S856
sym_walk w871 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 871 S871
sym_walk w879 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 879 S879

theorem w700_ok1 : (keeps w700.S0 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12] && w700.S0.reg .rax == some (.load
    0 104 8) && w700.S0.reg .rcx == some (.load 0 392 8) && w700.S0.reg .rdx == some (.bin .add .W64 (.load 0 160 8)
    (.lit 1)) && w700.S0.reg .rsi == some (.load 0 784 8) && w700.S0.reg .rsp == some (.ptr 0 32) && w700.S0.reg
    .r13 == some (.ptr 0 720) && w700.S0.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w700.S0.reg .r15
    == some (.load 0 152 8) && loadSym w700.S0.mem 0 400 8 == .bin .add .W64 (.reg .r14) (.lit 1)) = true := by
  decide +kernel

theorem w700_ok2 : (loadSym w700.S0.mem 1 80 8 == .load 0 104 8 && loadSym w700.S0.mem 1 72 8 == .bin .bzhi .W64
    (.load 0 152 8) (.bin .and .W32 (.reg .r15) (.lit 63)) && loadSym w700.S0.mem 1 24 8 == .load 0 744 8 && loadSym
    w700.S0.mem 1 16 8 == .load 0 736 8 && loadSym w700.S0.mem 1 8 8 == .load 0 728 8 && loadSym w700.S0.mem 1 0 8
    == .load 0 720 8 && loadSym w700.S0.mem 1 56 8 == .load 0 776 8 && loadSym w700.S0.mem 1 48 8 == .load 0 768 8
    && loadSym w700.S0.mem 1 40 8 == .load 0 760 8 && loadSym w700.S0.mem 1 32 8 == .load 0 752 8) = true := by
  decide +kernel

theorem w700_ok3 : (loadSym w700.S0.mem 1 64 8 == .load 0 784 8 && writesWithin w700.S0 [(0, 400, 408), (1, 0, 88)]
    && w700.S0.regions == [5456, 88, 16, 8] && keeps w700.S1 [.rbx, .rbp, .r10, .r11, .r12] && w700.S1.reg .rax ==
    some (.load 0 408 8) && w700.S1.reg .rcx == some (.load 0 352 8) && w700.S1.reg .rdx == some (.bin .shl .W64
    (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) && w700.S1.reg .rsi == some (.bin .and
    .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)) && w700.S1.reg .rdi == some (.bin .sub .W64 (.bin .add .W64
    (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) (.lit
    1152921504606846976)) (.lit 1)) && w700.S1.reg .rsp == some (.ptr 0 32)) = true := by
  decide +kernel

theorem w700_ok4 : (w700.S1.reg .r8 == some (.load 0 192 8) && w700.S1.reg .r9 == some (.load 0 80 8) && w700.S1.reg
    .r13 == some (.ptr 0 720) && w700.S1.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w700.S1.reg .r15
    == some (.load 0 152 8) && loadSym w700.S1.mem 0 1144 8 == .load 0 600 8 && loadSym w700.S1.mem 0 1136 8 ==
    .load 0 592 8 && loadSym w700.S1.mem 0 1208 8 == .load 0 384 8 && loadSym w700.S1.mem 0 1200 8 == .load 0 376 8
    && loadSym w700.S1.mem 0 1192 8 == .load 0 368 8) = true := by
  decide +kernel

theorem w700_ok5 : (loadSym w700.S1.mem 0 1184 8 == .load 0 360 8 && loadSym w700.S1.mem 0 1216 8 == .load 0 392 8
    && loadSym w700.S1.mem 0 1128 8 == .load 0 344 8 && loadSym w700.S1.mem 0 1120 8 == .load 0 336 8 && loadSym
    w700.S1.mem 0 400 8 == .bin .add .W64 (.reg .r14) (.lit 1) && loadSym w700.S1.mem 1 80 8 == .load 0 104 8 &&
    loadSym w700.S1.mem 1 72 8 == .bin .bzhi .W64 (.load 0 152 8) (.bin .and .W32 (.reg .r15) (.lit 63)) && loadSym
    w700.S1.mem 1 24 8 == .load 0 744 8 && loadSym w700.S1.mem 1 16 8 == .load 0 736 8 && loadSym w700.S1.mem 1 8 8
    == .load 0 728 8) = true := by
  decide +kernel

theorem w700_ok6 : (loadSym w700.S1.mem 1 0 8 == .load 0 720 8 && loadSym w700.S1.mem 1 56 8 == .load 0 776 8 &&
    loadSym w700.S1.mem 1 48 8 == .load 0 768 8 && loadSym w700.S1.mem 1 40 8 == .load 0 760 8 && loadSym
    w700.S1.mem 1 32 8 == .load 0 752 8 && loadSym w700.S1.mem 1 64 8 == .load 0 784 8 && writesWithin w700.S1 [(0,
    400, 408), (0, 1120, 1152), (0, 1184, 1224), (1, 0, 88)] && w700.S1.regions == [5456, 88, 16, 8] && keeps
    w700.S2 [.rbx, .rbp, .r10, .r11, .r12] && w700.S2.reg .rax == some (.load 0 408 8)) = true := by
  decide +kernel

theorem w700_ok7 : (w700.S2.reg .rcx == some (.load 0 352 8) && w700.S2.reg .rdx == some (.bin .shl .W64 (.lit 1)
    (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) && w700.S2.reg .rsi == some (.bin .shr .W64 (.load
    0 192 8) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) && w700.S2.reg .rsp == some (.ptr 0 32)
    && w700.S2.reg .r8 == some (.load 0 192 8) && w700.S2.reg .r9 == some (.load 0 80 8) && w700.S2.reg .r13 == some
    (.ptr 0 720) && w700.S2.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w700.S2.reg .r15 == some
    (.load 0 152 8) && loadSym w700.S2.mem 0 1144 8 == .load 0 600 8) = true := by
  decide +kernel

theorem w700_ok8 : (loadSym w700.S2.mem 0 1136 8 == .load 0 592 8 && loadSym w700.S2.mem 0 1208 8 == .load 0 384 8
    && loadSym w700.S2.mem 0 1200 8 == .load 0 376 8 && loadSym w700.S2.mem 0 1192 8 == .load 0 368 8 && loadSym
    w700.S2.mem 0 1184 8 == .load 0 360 8 && loadSym w700.S2.mem 0 1216 8 == .load 0 392 8 && loadSym w700.S2.mem 0
    1128 8 == .load 0 344 8 && loadSym w700.S2.mem 0 1120 8 == .load 0 336 8 && loadSym w700.S2.mem 0 400 8 == .bin
    .add .W64 (.reg .r14) (.lit 1) && loadSym w700.S2.mem 1 80 8 == .load 0 104 8) = true := by
  decide +kernel

theorem w700_ok9 : (loadSym w700.S2.mem 1 72 8 == .bin .bzhi .W64 (.load 0 152 8) (.bin .and .W32 (.reg .r15) (.lit
    63)) && loadSym w700.S2.mem 1 24 8 == .load 0 744 8 && loadSym w700.S2.mem 1 16 8 == .load 0 736 8 && loadSym
    w700.S2.mem 1 8 8 == .load 0 728 8 && loadSym w700.S2.mem 1 0 8 == .load 0 720 8 && loadSym w700.S2.mem 1 56 8
    == .load 0 776 8 && loadSym w700.S2.mem 1 48 8 == .load 0 768 8 && loadSym w700.S2.mem 1 40 8 == .load 0 760 8
    && loadSym w700.S2.mem 1 32 8 == .load 0 752 8 && loadSym w700.S2.mem 1 64 8 == .load 0 784 8) = true := by
  decide +kernel

theorem w700_ok10 : (writesWithin w700.S2 [(0, 400, 408), (0, 1120, 1152), (0, 1184, 1224), (1, 0, 88)] &&
    w700.S2.regions == [5456, 88, 16, 8] && keeps w700.S3 [.rbx, .rbp, .r10, .r11, .r12] && w700.S3.reg .rax == some
    (.lit 0) && w700.S3.reg .rcx == some (.lit 8) && w700.S3.reg .rdx == some (.bin .shl .W64 (.lit 1) (.bin .and
    .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) && w700.S3.reg .rsi == some (.bin .shr .W64 (.load 0 192 8)
    (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) && w700.S3.reg .rsp == some (.ptr 0 32) &&
    w700.S3.reg .r8 == some (.load 0 192 8) && w700.S3.reg .r9 == some (.load 0 80 8)) = true := by
  decide +kernel

theorem w700_ok11 : (w700.S3.reg .r13 == some (.ptr 0 720) && w700.S3.reg .r14 == some (.bin .add .W64 (.reg .r14)
    (.lit 1)) && w700.S3.reg .r15 == some (.load 0 152 8) && loadSym w700.S3.mem 0 864 8 == .lit 0 && loadSym
    w700.S3.mem 0 856 8 == .lit 8 && loadSym w700.S3.mem 0 848 8 == .lit 0 && loadSym w700.S3.mem 0 840 8 == .lit 0
    && loadSym w700.S3.mem 0 832 8 == .lit 8 && loadSym w700.S3.mem 0 824 8 == .lit 0 && loadSym w700.S3.mem 0 904 8
    == .bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) = true := by
  decide +kernel

theorem w700_ok12 : (loadSym w700.S3.mem 0 896 8 == .load 0 192 8 && loadSym w700.S3.mem 0 888 8 == .load 2 8 8 &&
    loadSym w700.S3.mem 0 880 8 == .load 2 0 8 && loadSym w700.S3.mem 0 872 8 == .lit 18446744073709551615 &&
    loadSym w700.S3.mem 0 816 8 == .load 0 80 8 && loadSym w700.S3.mem 0 808 8 == .load 0 600 8 && loadSym
    w700.S3.mem 0 800 8 == .load 0 592 8 && loadSym w700.S3.mem 0 792 8 == .load 0 408 8 && loadSym w700.S3.mem 0
    784 8 == .bin .add .W64 (.reg .r14) (.lit 1) && loadSym w700.S3.mem 0 776 8 == .load 0 392 8) = true := by
  decide +kernel

theorem w700_ok13 : (loadSym w700.S3.mem 0 768 8 == .load 0 384 8 && loadSym w700.S3.mem 0 760 8 == .load 0 376 8 &&
    loadSym w700.S3.mem 0 752 8 == .load 0 368 8 && loadSym w700.S3.mem 0 744 8 == .load 0 360 8 && loadSym
    w700.S3.mem 0 736 8 == .load 0 352 8 && loadSym w700.S3.mem 0 728 8 == .load 0 344 8 && loadSym w700.S3.mem 0
    720 8 == .load 0 336 8 && loadSym w700.S3.mem 0 1144 8 == .load 0 600 8 && loadSym w700.S3.mem 0 1136 8 == .load
    0 592 8 && loadSym w700.S3.mem 0 1208 8 == .load 0 384 8) = true := by
  decide +kernel

theorem w700_ok14 : (loadSym w700.S3.mem 0 1200 8 == .load 0 376 8 && loadSym w700.S3.mem 0 1192 8 == .load 0 368 8
    && loadSym w700.S3.mem 0 1184 8 == .load 0 360 8 && loadSym w700.S3.mem 0 1216 8 == .load 0 392 8 && loadSym
    w700.S3.mem 0 1128 8 == .load 0 344 8 && loadSym w700.S3.mem 0 1120 8 == .load 0 336 8 && loadSym w700.S3.mem 0
    400 8 == .bin .add .W64 (.reg .r14) (.lit 1) && loadSym w700.S3.mem 1 80 8 == .load 0 104 8 && loadSym
    w700.S3.mem 1 72 8 == .bin .bzhi .W64 (.load 0 152 8) (.bin .and .W32 (.reg .r15) (.lit 63)) && loadSym
    w700.S3.mem 1 24 8 == .load 0 744 8) = true := by
  decide +kernel

theorem w700_ok15 : (loadSym w700.S3.mem 1 16 8 == .load 0 736 8 && loadSym w700.S3.mem 1 8 8 == .load 0 728 8 &&
    loadSym w700.S3.mem 1 0 8 == .load 0 720 8 && loadSym w700.S3.mem 1 56 8 == .load 0 776 8 && loadSym w700.S3.mem
    1 48 8 == .load 0 768 8 && loadSym w700.S3.mem 1 40 8 == .load 0 760 8 && loadSym w700.S3.mem 1 32 8 == .load 0
    752 8 && loadSym w700.S3.mem 1 64 8 == .load 0 784 8 && writesWithin w700.S3 [(0, 400, 408), (0, 720, 912), (0,
    1120, 1152), (0, 1184, 1224), (1, 0, 88)] && w700.S3.regions == [5456, 88, 16, 8]) = true := by
  decide +kernel

theorem w700_ok16 : (keeps w700.S4 [.rbx, .rbp, .r10, .r11, .r12] && w700.S4.reg .rax == some (.load 3 0 8) &&
    w700.S4.reg .rcx == some (.lit 8) && w700.S4.reg .rdx == some (.lit 192) && w700.S4.reg .rsi == some (.ptr 0
    720) && w700.S4.reg .rdi == some (.ptr 0 336) && w700.S4.reg .rsp == some (.ptr 0 24) && w700.S4.reg .r8 == some
    (.load 0 192 8) && w700.S4.reg .r9 == some (.load 0 80 8) && w700.S4.reg .r13 == some (.ptr 0 720)) = true := by
  decide +kernel

theorem w700_ok17 : (w700.S4.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w700.S4.reg .r15 == some
    (.load 0 152 8) && loadSym w700.S4.mem 0 24 8 == .retAddr && loadSym w700.S4.mem 0 192 8 == .load 3 0 8 &&
    loadSym w700.S4.mem 0 864 8 == .lit 0 && loadSym w700.S4.mem 0 856 8 == .lit 8 && loadSym w700.S4.mem 0 848 8 ==
    .lit 0 && loadSym w700.S4.mem 0 840 8 == .lit 0 && loadSym w700.S4.mem 0 832 8 == .lit 8 && loadSym w700.S4.mem
    0 824 8 == .lit 0) = true := by
  decide +kernel

theorem w700_ok18 : (loadSym w700.S4.mem 0 904 8 == .bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load
    0 408 8)) (.lit 63)) && loadSym w700.S4.mem 0 896 8 == .load 0 192 8 && loadSym w700.S4.mem 0 888 8 == .load 2 8
    8 && loadSym w700.S4.mem 0 880 8 == .load 2 0 8 && loadSym w700.S4.mem 0 872 8 == .lit 18446744073709551615 &&
    loadSym w700.S4.mem 0 816 8 == .load 0 80 8 && loadSym w700.S4.mem 0 808 8 == .load 0 600 8 && loadSym
    w700.S4.mem 0 800 8 == .load 0 592 8 && loadSym w700.S4.mem 0 792 8 == .load 0 408 8 && loadSym w700.S4.mem 0
    784 8 == .bin .add .W64 (.reg .r14) (.lit 1)) = true := by
  decide +kernel

theorem w700_ok19 : (loadSym w700.S4.mem 0 776 8 == .load 0 392 8 && loadSym w700.S4.mem 0 768 8 == .load 0 384 8 &&
    loadSym w700.S4.mem 0 760 8 == .load 0 376 8 && loadSym w700.S4.mem 0 752 8 == .load 0 368 8 && loadSym
    w700.S4.mem 0 744 8 == .load 0 360 8 && loadSym w700.S4.mem 0 736 8 == .load 0 352 8 && loadSym w700.S4.mem 0
    728 8 == .load 0 344 8 && loadSym w700.S4.mem 0 720 8 == .load 0 336 8 && loadSym w700.S4.mem 0 1144 8 == .load
    0 600 8 && loadSym w700.S4.mem 0 1136 8 == .load 0 592 8) = true := by
  decide +kernel

theorem w700_ok20 : (loadSym w700.S4.mem 0 1208 8 == .load 0 384 8 && loadSym w700.S4.mem 0 1200 8 == .load 0 376 8
    && loadSym w700.S4.mem 0 1192 8 == .load 0 368 8 && loadSym w700.S4.mem 0 1184 8 == .load 0 360 8 && loadSym
    w700.S4.mem 0 1216 8 == .load 0 392 8 && loadSym w700.S4.mem 0 1128 8 == .load 0 344 8 && loadSym w700.S4.mem 0
    1120 8 == .load 0 336 8 && loadSym w700.S4.mem 0 400 8 == .bin .add .W64 (.reg .r14) (.lit 1) && loadSym
    w700.S4.mem 1 80 8 == .load 0 104 8 && loadSym w700.S4.mem 1 72 8 == .bin .bzhi .W64 (.load 0 152 8) (.bin .and
    .W32 (.reg .r15) (.lit 63))) = true := by
  decide +kernel

theorem w700_ok21 : (loadSym w700.S4.mem 1 24 8 == .load 0 744 8 && loadSym w700.S4.mem 1 16 8 == .load 0 736 8 &&
    loadSym w700.S4.mem 1 8 8 == .load 0 728 8 && loadSym w700.S4.mem 1 0 8 == .load 0 720 8 && loadSym w700.S4.mem
    1 56 8 == .load 0 776 8 && loadSym w700.S4.mem 1 48 8 == .load 0 768 8 && loadSym w700.S4.mem 1 40 8 == .load 0
    760 8 && loadSym w700.S4.mem 1 32 8 == .load 0 752 8 && loadSym w700.S4.mem 1 64 8 == .load 0 784 8 &&
    writesWithin w700.S4 [(0, 24, 32), (0, 192, 200), (0, 400, 408), (0, 720, 912), (0, 1120, 1152), (0, 1184,
    1224), (1, 0, 88)]) = true := by
  decide +kernel

theorem w700_ok22 : (w700.S4.regions == [5456, 88, 16, 8] && keeps w700.S5 [.rbx, .rbp, .r10, .r11] && w700.S5.reg
    .rax == some (.load 3 0 8) && w700.S5.reg .rcx == some (.lit 8) && w700.S5.reg .rdx == some (.bin .shl .W64
    (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) && w700.S5.reg .rsi == some (.bin .shr
    .W64 (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) && w700.S5.reg .rsp == some
    (.ptr 0 32) && w700.S5.reg .r8 == some (.load 0 192 8) && w700.S5.reg .r9 == some (.load 0 80 8) && w700.S5.reg
    .r12 == some (.ptr 0 336)) = true := by
  decide +kernel

theorem w700_ok23 : (w700.S5.reg .r13 == some (.ptr 0 720) && w700.S5.reg .r14 == some (.ptr 0 872) && w700.S5.reg
    .r15 == some (.lit 0) && loadSym w700.S5.mem 0 192 8 == .load 3 0 8 && loadSym w700.S5.mem 0 864 8 == .lit 0 &&
    loadSym w700.S5.mem 0 856 8 == .lit 8 && loadSym w700.S5.mem 0 848 8 == .lit 0 && loadSym w700.S5.mem 0 840 8 ==
    .lit 0 && loadSym w700.S5.mem 0 832 8 == .lit 8 && loadSym w700.S5.mem 0 824 8 == .lit 0) = true := by
  decide +kernel

theorem w700_ok24 : (loadSym w700.S5.mem 0 904 8 == .bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load
    0 408 8)) (.lit 63)) && loadSym w700.S5.mem 0 896 8 == .load 0 192 8 && loadSym w700.S5.mem 0 888 8 == .load 2 8
    8 && loadSym w700.S5.mem 0 880 8 == .load 2 0 8 && loadSym w700.S5.mem 0 872 8 == .lit 18446744073709551615 &&
    loadSym w700.S5.mem 0 816 8 == .load 0 80 8 && loadSym w700.S5.mem 0 808 8 == .load 0 600 8 && loadSym
    w700.S5.mem 0 800 8 == .load 0 592 8 && loadSym w700.S5.mem 0 792 8 == .load 0 408 8 && loadSym w700.S5.mem 0
    784 8 == .bin .add .W64 (.reg .r14) (.lit 1)) = true := by
  decide +kernel

theorem w700_ok25 : (loadSym w700.S5.mem 0 776 8 == .load 0 392 8 && loadSym w700.S5.mem 0 768 8 == .load 0 384 8 &&
    loadSym w700.S5.mem 0 760 8 == .load 0 376 8 && loadSym w700.S5.mem 0 752 8 == .load 0 368 8 && loadSym
    w700.S5.mem 0 744 8 == .load 0 360 8 && loadSym w700.S5.mem 0 736 8 == .load 0 352 8 && loadSym w700.S5.mem 0
    728 8 == .load 0 344 8 && loadSym w700.S5.mem 0 720 8 == .load 0 336 8 && loadSym w700.S5.mem 0 1144 8 == .load
    0 600 8 && loadSym w700.S5.mem 0 1136 8 == .load 0 592 8) = true := by
  decide +kernel

theorem w700_ok26 : (loadSym w700.S5.mem 0 1208 8 == .load 0 384 8 && loadSym w700.S5.mem 0 1200 8 == .load 0 376 8
    && loadSym w700.S5.mem 0 1192 8 == .load 0 368 8 && loadSym w700.S5.mem 0 1184 8 == .load 0 360 8 && loadSym
    w700.S5.mem 0 1216 8 == .load 0 392 8 && loadSym w700.S5.mem 0 1128 8 == .load 0 344 8 && loadSym w700.S5.mem 0
    1120 8 == .load 0 336 8 && loadSym w700.S5.mem 0 400 8 == .bin .add .W64 (.reg .r14) (.lit 1) && loadSym
    w700.S5.mem 1 80 8 == .load 0 104 8 && loadSym w700.S5.mem 1 72 8 == .bin .bzhi .W64 (.load 0 152 8) (.bin .and
    .W32 (.reg .r15) (.lit 63))) = true := by
  decide +kernel

theorem w700_ok27 : (loadSym w700.S5.mem 1 24 8 == .load 0 744 8 && loadSym w700.S5.mem 1 16 8 == .load 0 736 8 &&
    loadSym w700.S5.mem 1 8 8 == .load 0 728 8 && loadSym w700.S5.mem 1 0 8 == .load 0 720 8 && loadSym w700.S5.mem
    1 56 8 == .load 0 776 8 && loadSym w700.S5.mem 1 48 8 == .load 0 768 8 && loadSym w700.S5.mem 1 40 8 == .load 0
    760 8 && loadSym w700.S5.mem 1 32 8 == .load 0 752 8 && loadSym w700.S5.mem 1 64 8 == .load 0 784 8 &&
    writesWithin w700.S5 [(0, 192, 200), (0, 400, 408), (0, 720, 912), (0, 1120, 1152), (0, 1184, 1224), (1, 0,
    88)]) = true := by
  decide +kernel

theorem w700_ok28 : (w700.S5.regions == [5456, 88, 16, 8] && keeps w700.S6 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12]
    && w700.S6.reg .rax == some (.load 0 104 8) && w700.S6.reg .rcx == some (.load 0 392 8) && w700.S6.reg .rdx ==
    some (.bin .mul .W64 (.reg .r14) (.lit 88)) && w700.S6.reg .rsi == some (.load 0 784 8) && w700.S6.reg .rdi ==
    some (.reg .rbx) && w700.S6.reg .rsp == some (.ptr 0 24) && w700.S6.reg .r13 == some (.ptr 0 720) && w700.S6.reg
    .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1))) = true := by
  decide +kernel

theorem w700_ok29 : (w700.S6.reg .r15 == some (.load 0 152 8) && loadSym w700.S6.mem 0 24 8 == .retAddr && loadSym
    w700.S6.mem 0 400 8 == .bin .add .W64 (.reg .r14) (.lit 1) && loadSym w700.S6.mem 1 80 8 == .load 0 104 8 &&
    loadSym w700.S6.mem 1 72 8 == .bin .bzhi .W64 (.load 0 152 8) (.bin .and .W32 (.reg .r15) (.lit 63)) && loadSym
    w700.S6.mem 1 24 8 == .load 0 744 8 && loadSym w700.S6.mem 1 16 8 == .load 0 736 8 && loadSym w700.S6.mem 1 8 8
    == .load 0 728 8 && loadSym w700.S6.mem 1 0 8 == .load 0 720 8 && loadSym w700.S6.mem 1 56 8 == .load 0 776 8) =
    true := by
  decide +kernel

theorem w700_ok30 : (loadSym w700.S6.mem 1 48 8 == .load 0 768 8 && loadSym w700.S6.mem 1 40 8 == .load 0 760 8 &&
    loadSym w700.S6.mem 1 32 8 == .load 0 752 8 && loadSym w700.S6.mem 1 64 8 == .load 0 784 8 && writesWithin
    w700.S6 [(0, 24, 32), (0, 400, 408), (1, 0, 88)] && w700.S6.regions == [5456, 88, 16, 8]) = true := by
  decide +kernel


theorem w723_ok1 : (keeps w723.S0 [.rax, .rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w723.S0.reg .rdx == some (.bin .add .W64 (.load 0 160 8) (.lit 1)) && w723.S0.reg .rsp == some (.ptr 0 32) &&
    w723.S0.reg .r13 == some (.ptr 0 720) && w723.S0.mem == [] && w723.S0.regions == [5456, 16, 8] && keeps w723.S1
    [.rbx, .rbp, .r10, .r11, .r12, .r14, .r15] && w723.S1.reg .rax == some (.load 0 408 8) && w723.S1.reg .rcx ==
    some (.load 0 352 8) && w723.S1.reg .rdx == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32
    (.load 0 408 8)) (.lit 63)))) = true := by
  decide +kernel

theorem w723_ok2 : (w723.S1.reg .rsi == some (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)) &&
    w723.S1.reg .rdi == some (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc
    .W32 (.load 0 408 8)) (.lit 63))) (.lit 1152921504606846976)) (.lit 1)) && w723.S1.reg .rsp == some (.ptr 0 32)
    && w723.S1.reg .r8 == some (.load 0 192 8) && w723.S1.reg .r9 == some (.load 0 80 8) && w723.S1.reg .r13 == some
    (.ptr 0 720) && loadSym w723.S1.mem 0 1144 8 == .load 0 600 8 && loadSym w723.S1.mem 0 1136 8 == .load 0 592 8
    && loadSym w723.S1.mem 0 1208 8 == .load 0 384 8 && loadSym w723.S1.mem 0 1200 8 == .load 0 376 8) = true := by
  decide +kernel

theorem w723_ok3 : (loadSym w723.S1.mem 0 1192 8 == .load 0 368 8 && loadSym w723.S1.mem 0 1184 8 == .load 0 360 8
    && loadSym w723.S1.mem 0 1216 8 == .load 0 392 8 && loadSym w723.S1.mem 0 1128 8 == .load 0 344 8 && loadSym
    w723.S1.mem 0 1120 8 == .load 0 336 8 && writesWithin w723.S1 [(0, 1120, 1152), (0, 1184, 1224)] &&
    w723.S1.regions == [5456, 16, 8] && keeps w723.S2 [.rbx, .rbp, .r10, .r11, .r12, .r14, .r15] && w723.S2.reg .rax
    == some (.load 0 408 8) && w723.S2.reg .rcx == some (.load 0 352 8)) = true := by
  decide +kernel

theorem w723_ok4 : (w723.S2.reg .rdx == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408
    8)) (.lit 63))) && w723.S2.reg .rsi == some (.bin .shr .W64 (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32
    (.load 0 408 8)) (.lit 63))) && w723.S2.reg .rdi == some (.bin .mul .W64 (.bin .add .W64 (.load 0 352 8) (.bin
    .shl .W64 (.reg .r14) (.lit 7))) (.bin .shr .W64 (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32 (.load 0 408
    8)) (.lit 63)))) && w723.S2.reg .rsp == some (.ptr 0 32) && w723.S2.reg .r8 == some (.load 0 192 8) &&
    w723.S2.reg .r9 == some (.load 0 80 8) && w723.S2.reg .r13 == some (.ptr 0 720) && loadSym w723.S2.mem 0 1144 8
    == .load 0 600 8 && loadSym w723.S2.mem 0 1136 8 == .load 0 592 8 && loadSym w723.S2.mem 0 1208 8 == .load 0 384
    8) = true := by
  decide +kernel

theorem w723_ok5 : (loadSym w723.S2.mem 0 1200 8 == .load 0 376 8 && loadSym w723.S2.mem 0 1192 8 == .load 0 368 8
    && loadSym w723.S2.mem 0 1184 8 == .load 0 360 8 && loadSym w723.S2.mem 0 1216 8 == .load 0 392 8 && loadSym
    w723.S2.mem 0 1128 8 == .load 0 344 8 && loadSym w723.S2.mem 0 1120 8 == .load 0 336 8 && writesWithin w723.S2
    [(0, 1120, 1152), (0, 1184, 1224)] && w723.S2.regions == [5456, 16, 8] && keeps w723.S3 [.rbx, .rbp, .r10, .r11,
    .r12, .r14, .r15] && w723.S3.reg .rax == some (.lit 0)) = true := by
  decide +kernel

theorem w723_ok6 : (w723.S3.reg .rcx == some (.lit 8) && w723.S3.reg .rdx == some (.bin .shl .W64 (.lit 1) (.bin
    .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) && w723.S3.reg .rsi == some (.bin .shr .W64 (.load 0 192
    8) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) && w723.S3.reg .rdi == some (.bin .mul .W64
    (.bin .add .W64 (.load 0 352 8) (.bin .shl .W64 (.reg .r14) (.lit 7))) (.bin .shr .W64 (.load 0 192 8) (.bin
    .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)))) && w723.S3.reg .rsp == some (.ptr 0 32) && w723.S3.reg
    .r8 == some (.load 0 192 8) && w723.S3.reg .r9 == some (.load 0 80 8) && w723.S3.reg .r13 == some (.ptr 0 720)
    && loadSym w723.S3.mem 0 864 8 == .lit 0 && loadSym w723.S3.mem 0 856 8 == .lit 8) = true := by
  decide +kernel

theorem w723_ok7 : (loadSym w723.S3.mem 0 848 8 == .lit 0 && loadSym w723.S3.mem 0 840 8 == .lit 0 && loadSym
    w723.S3.mem 0 832 8 == .lit 8 && loadSym w723.S3.mem 0 824 8 == .lit 0 && loadSym w723.S3.mem 0 904 8 == .bin
    .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)) && loadSym w723.S3.mem 0 896 8
    == .load 0 192 8 && loadSym w723.S3.mem 0 888 8 == .load 1 8 8 && loadSym w723.S3.mem 0 880 8 == .load 1 0 8 &&
    loadSym w723.S3.mem 0 872 8 == .lit 18446744073709551615 && loadSym w723.S3.mem 0 816 8 == .load 0 80 8) = true
    := by
  decide +kernel

theorem w723_ok8 : (loadSym w723.S3.mem 0 808 8 == .load 0 600 8 && loadSym w723.S3.mem 0 800 8 == .load 0 592 8 &&
    loadSym w723.S3.mem 0 792 8 == .load 0 408 8 && loadSym w723.S3.mem 0 784 8 == .reg .r14 && loadSym w723.S3.mem
    0 776 8 == .load 0 392 8 && loadSym w723.S3.mem 0 768 8 == .load 0 384 8 && loadSym w723.S3.mem 0 760 8 == .load
    0 376 8 && loadSym w723.S3.mem 0 752 8 == .load 0 368 8 && loadSym w723.S3.mem 0 744 8 == .load 0 360 8 &&
    loadSym w723.S3.mem 0 736 8 == .load 0 352 8) = true := by
  decide +kernel

theorem w723_ok9 : (loadSym w723.S3.mem 0 728 8 == .load 0 344 8 && loadSym w723.S3.mem 0 720 8 == .load 0 336 8 &&
    loadSym w723.S3.mem 0 1144 8 == .load 0 600 8 && loadSym w723.S3.mem 0 1136 8 == .load 0 592 8 && loadSym
    w723.S3.mem 0 1208 8 == .load 0 384 8 && loadSym w723.S3.mem 0 1200 8 == .load 0 376 8 && loadSym w723.S3.mem 0
    1192 8 == .load 0 368 8 && loadSym w723.S3.mem 0 1184 8 == .load 0 360 8 && loadSym w723.S3.mem 0 1216 8 ==
    .load 0 392 8 && loadSym w723.S3.mem 0 1128 8 == .load 0 344 8) = true := by
  decide +kernel

theorem w723_ok10 : (loadSym w723.S3.mem 0 1120 8 == .load 0 336 8 && writesWithin w723.S3 [(0, 720, 912), (0, 1120,
    1152), (0, 1184, 1224)] && w723.S3.regions == [5456, 16, 8] && keeps w723.S4 [.rbx, .rbp, .r10, .r11, .r12,
    .r14, .r15] && w723.S4.reg .rax == some (.load 2 0 8) && w723.S4.reg .rcx == some (.lit 8) && w723.S4.reg .rdx
    == some (.lit 192) && w723.S4.reg .rsi == some (.ptr 0 720) && w723.S4.reg .rdi == some (.ptr 0 336) &&
    w723.S4.reg .rsp == some (.ptr 0 24)) = true := by
  decide +kernel

theorem w723_ok11 : (w723.S4.reg .r8 == some (.load 0 192 8) && w723.S4.reg .r9 == some (.load 0 80 8) &&
    w723.S4.reg .r13 == some (.ptr 0 720) && loadSym w723.S4.mem 0 24 8 == .retAddr && loadSym w723.S4.mem 0 192 8
    == .load 2 0 8 && loadSym w723.S4.mem 0 864 8 == .lit 0 && loadSym w723.S4.mem 0 856 8 == .lit 8 && loadSym
    w723.S4.mem 0 848 8 == .lit 0 && loadSym w723.S4.mem 0 840 8 == .lit 0 && loadSym w723.S4.mem 0 832 8 == .lit 8)
    = true := by
  decide +kernel

theorem w723_ok12 : (loadSym w723.S4.mem 0 824 8 == .lit 0 && loadSym w723.S4.mem 0 904 8 == .bin .shl .W64 (.lit 1)
    (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)) && loadSym w723.S4.mem 0 896 8 == .load 0 192 8 &&
    loadSym w723.S4.mem 0 888 8 == .load 1 8 8 && loadSym w723.S4.mem 0 880 8 == .load 1 0 8 && loadSym w723.S4.mem
    0 872 8 == .lit 18446744073709551615 && loadSym w723.S4.mem 0 816 8 == .load 0 80 8 && loadSym w723.S4.mem 0 808
    8 == .load 0 600 8 && loadSym w723.S4.mem 0 800 8 == .load 0 592 8 && loadSym w723.S4.mem 0 792 8 == .load 0 408
    8) = true := by
  decide +kernel

theorem w723_ok13 : (loadSym w723.S4.mem 0 784 8 == .reg .r14 && loadSym w723.S4.mem 0 776 8 == .load 0 392 8 &&
    loadSym w723.S4.mem 0 768 8 == .load 0 384 8 && loadSym w723.S4.mem 0 760 8 == .load 0 376 8 && loadSym
    w723.S4.mem 0 752 8 == .load 0 368 8 && loadSym w723.S4.mem 0 744 8 == .load 0 360 8 && loadSym w723.S4.mem 0
    736 8 == .load 0 352 8 && loadSym w723.S4.mem 0 728 8 == .load 0 344 8 && loadSym w723.S4.mem 0 720 8 == .load 0
    336 8 && loadSym w723.S4.mem 0 1144 8 == .load 0 600 8) = true := by
  decide +kernel

theorem w723_ok14 : (loadSym w723.S4.mem 0 1136 8 == .load 0 592 8 && loadSym w723.S4.mem 0 1208 8 == .load 0 384 8
    && loadSym w723.S4.mem 0 1200 8 == .load 0 376 8 && loadSym w723.S4.mem 0 1192 8 == .load 0 368 8 && loadSym
    w723.S4.mem 0 1184 8 == .load 0 360 8 && loadSym w723.S4.mem 0 1216 8 == .load 0 392 8 && loadSym w723.S4.mem 0
    1128 8 == .load 0 344 8 && loadSym w723.S4.mem 0 1120 8 == .load 0 336 8 && writesWithin w723.S4 [(0, 24, 32),
    (0, 192, 200), (0, 720, 912), (0, 1120, 1152), (0, 1184, 1224)] && w723.S4.regions == [5456, 16, 8]) = true :=
    by
  decide +kernel

theorem w723_ok15 : (keeps w723.S5 [.rbx, .rbp, .r10, .r11] && w723.S5.reg .rax == some (.load 2 0 8) && w723.S5.reg
    .rcx == some (.lit 8) && w723.S5.reg .rdx == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32
    (.load 0 408 8)) (.lit 63))) && w723.S5.reg .rsi == some (.bin .shr .W64 (.load 0 192 8) (.bin .and .W32 (.un
    .trunc .W32 (.load 0 408 8)) (.lit 63))) && w723.S5.reg .rdi == some (.bin .mul .W64 (.bin .add .W64 (.load 0
    352 8) (.bin .shl .W64 (.reg .r14) (.lit 7))) (.bin .shr .W64 (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32
    (.load 0 408 8)) (.lit 63)))) && w723.S5.reg .rsp == some (.ptr 0 32) && w723.S5.reg .r8 == some (.load 0 192 8)
    && w723.S5.reg .r9 == some (.load 0 80 8) && w723.S5.reg .r12 == some (.ptr 0 336)) = true := by
  decide +kernel

theorem w723_ok16 : (w723.S5.reg .r13 == some (.ptr 0 720) && w723.S5.reg .r14 == some (.ptr 0 872) && w723.S5.reg
    .r15 == some (.lit 0) && loadSym w723.S5.mem 0 192 8 == .load 2 0 8 && loadSym w723.S5.mem 0 864 8 == .lit 0 &&
    loadSym w723.S5.mem 0 856 8 == .lit 8 && loadSym w723.S5.mem 0 848 8 == .lit 0 && loadSym w723.S5.mem 0 840 8 ==
    .lit 0 && loadSym w723.S5.mem 0 832 8 == .lit 8 && loadSym w723.S5.mem 0 824 8 == .lit 0) = true := by
  decide +kernel

theorem w723_ok17 : (loadSym w723.S5.mem 0 904 8 == .bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load
    0 408 8)) (.lit 63)) && loadSym w723.S5.mem 0 896 8 == .load 0 192 8 && loadSym w723.S5.mem 0 888 8 == .load 1 8
    8 && loadSym w723.S5.mem 0 880 8 == .load 1 0 8 && loadSym w723.S5.mem 0 872 8 == .lit 18446744073709551615 &&
    loadSym w723.S5.mem 0 816 8 == .load 0 80 8 && loadSym w723.S5.mem 0 808 8 == .load 0 600 8 && loadSym
    w723.S5.mem 0 800 8 == .load 0 592 8 && loadSym w723.S5.mem 0 792 8 == .load 0 408 8 && loadSym w723.S5.mem 0
    784 8 == .reg .r14) = true := by
  decide +kernel

theorem w723_ok18 : (loadSym w723.S5.mem 0 776 8 == .load 0 392 8 && loadSym w723.S5.mem 0 768 8 == .load 0 384 8 &&
    loadSym w723.S5.mem 0 760 8 == .load 0 376 8 && loadSym w723.S5.mem 0 752 8 == .load 0 368 8 && loadSym
    w723.S5.mem 0 744 8 == .load 0 360 8 && loadSym w723.S5.mem 0 736 8 == .load 0 352 8 && loadSym w723.S5.mem 0
    728 8 == .load 0 344 8 && loadSym w723.S5.mem 0 720 8 == .load 0 336 8 && loadSym w723.S5.mem 0 1144 8 == .load
    0 600 8 && loadSym w723.S5.mem 0 1136 8 == .load 0 592 8) = true := by
  decide +kernel

theorem w723_ok19 : (loadSym w723.S5.mem 0 1208 8 == .load 0 384 8 && loadSym w723.S5.mem 0 1200 8 == .load 0 376 8
    && loadSym w723.S5.mem 0 1192 8 == .load 0 368 8 && loadSym w723.S5.mem 0 1184 8 == .load 0 360 8 && loadSym
    w723.S5.mem 0 1216 8 == .load 0 392 8 && loadSym w723.S5.mem 0 1128 8 == .load 0 344 8 && loadSym w723.S5.mem 0
    1120 8 == .load 0 336 8 && writesWithin w723.S5 [(0, 192, 200), (0, 720, 912), (0, 1120, 1152), (0, 1184, 1224)]
    && w723.S5.regions == [5456, 16, 8]) = true := by
  decide +kernel


theorem w798_ok1 : (keeps w798.S0 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r15] && w798.S0.reg .rax == some
    (.load 0 736 8) && w798.S0.reg .rbx == some (.load 0 784 8) && w798.S0.reg .rdi == some (.ptr 0 872) &&
    w798.S0.reg .rbp == some (.bin .add .W64 (.load 0 736 8) (.bin .shl .W64 (.load 0 784 8) (.lit 7))) &&
    w798.S0.reg .rsp == some (.ptr 0 24) && w798.S0.reg .r12 == some (.ptr 0 336) && w798.S0.reg .r14 == some (.ptr
    0 872) && loadSym w798.S0.mem 0 24 8 == .retAddr && loadSym w798.S0.mem 0 56 8 == .load 0 736 8) = true := by
  decide +kernel

theorem w798_ok2 : (writesWithin w798.S0 [(0, 24, 32), (0, 56, 64)] && w798.S0.regions == [5456]) = true := by
  decide +kernel


theorem w808_ok1 : (keeps w808.S0 [.rbx, .rbp, .r9, .r10, .r11, .r15] && w808.S0.reg .rax == some (.load 0 888 8) &&
    w808.S0.reg .rcx == some (.lit 2) && w808.S0.reg .rdx == some (.bin .sub .W64 (.reg .rax) (.bin .shr .W64 (.reg
    .rax) (.lit 1))) && w808.S0.reg .rsi == some (.ptr 0 720) && w808.S0.reg .rdi == some (.ptr 0 336) &&
    w808.S0.reg .rsp == some (.ptr 0 24) && w808.S0.reg .r8 == some (.ptr 0 1296) && w808.S0.reg .r12 == some (.ptr
    0 336) && w808.S0.reg .r13 == some (.bin .sub .W64 (.reg .rax) (.bin .shr .W64 (.reg .rax) (.lit 1)))) = true :=
    by
  decide +kernel

theorem w808_ok2 : (w808.S0.reg .r14 == some (.ptr 0 872) && loadSym w808.S0.mem 0 24 8 == .retAddr && loadSym
    w808.S0.mem 0 1296 8 == .lit 0 && loadSym w808.S0.mem 0 1304 8 == .load 0 904 8 && loadSym w808.S0.mem 0 1320 8
    == .load 0 896 8 && loadSym w808.S0.mem 0 1312 8 == .load 0 888 8 && loadSym w808.S0.mem 0 120 8 == .reg .rbp &&
    loadSym w808.S0.mem 0 184 8 == .reg .r15 && loadSym w808.S0.mem 0 40 8 == .reg .rax && writesWithin w808.S0 [(0,
    24, 32), (0, 40, 48), (0, 120, 128), (0, 184, 192), (0, 1296, 1328)]) = true := by
  decide +kernel

theorem w808_ok3 : (w808.S0.regions == [5456] && keeps w808.S1 [.rbx, .rbp, .r9, .r10, .r11, .r15] && w808.S1.reg
    .rax == some (.bin .shr .W64 (.reg .rax) (.lit 1)) && w808.S1.reg .rcx == some (.lit 2) && w808.S1.reg .rdx ==
    some (.bin .sub .W64 (.reg .rax) (.bin .shr .W64 (.reg .rax) (.lit 1))) && w808.S1.reg .rsi == some (.ptr 0 720)
    && w808.S1.reg .rdi == some (.ptr 0 336) && w808.S1.reg .rsp == some (.ptr 0 24) && w808.S1.reg .r8 == some
    (.ptr 0 1296) && w808.S1.reg .r12 == some (.ptr 0 336)) = true := by
  decide +kernel

theorem w808_ok4 : (w808.S1.reg .r13 == some (.bin .sub .W64 (.reg .rax) (.bin .shr .W64 (.reg .rax) (.lit 1))) &&
    w808.S1.reg .r14 == some (.ptr 0 1296) && loadSym w808.S1.mem 0 24 8 == .retAddr && loadSym w808.S1.mem 0 1296 8
    == .lit 2 && loadSym w808.S1.mem 0 1304 8 == .ptr 0 872 && loadSym w808.S1.mem 0 120 8 == .reg .rbp && loadSym
    w808.S1.mem 0 184 8 == .reg .r15 && loadSym w808.S1.mem 0 40 8 == .reg .rax && writesWithin w808.S1 [(0, 24,
    32), (0, 40, 48), (0, 120, 128), (0, 184, 192), (0, 1296, 1312)] && w808.S1.regions == [5456]) = true := by
  decide +kernel


theorem w825_ok : (keeps w825.S0 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w825.S0.reg .rsi == some (.bin .mul .W64 (.reg .r13) (.reg .rbp)) && w825.S0.reg .rdi == some (.ptr 0 1296) &&
    w825.S0.reg .rsp == some (.ptr 0 24) && w825.S0.reg .r12 == some (.ptr 0 336) &&
    w825.S0.reg .r14 == some (.ptr 0 1296) && loadSym w825.S0.mem 0 24 8 == .retAddr &&
    writesWithin w825.S0 [(0, 24, 32)] && w825.S0.regions == [5456]) = true := by
  decide +kernel

theorem w829_ok1 : (keeps w829.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] && w829.S0.reg
    .rax == some (.load 0 1312 8) && w829.S0.reg .rcx == some (.ptr 0 800) && w829.S0.reg .rsp == some (.ptr 0 32)
    && w829.S0.reg .r12 == some (.ptr 0 336) && w829.S0.reg .r14 == some (.ptr 0 1296) && loadSym w829.S0.mem 0 856
    8 == .load 0 1304 8 && loadSym w829.S0.mem 0 848 8 == .load 0 1296 8 && loadSym w829.S0.mem 0 864 8 == .load 0
    1312 8 && writesWithin w829.S0 [(0, 848, 872)]) = true := by
  decide +kernel

theorem w829_ok2 : (w829.S0.regions == [5456] && keeps w829.S1 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13,
    .r15] && w829.S1.reg .rax == some (.load 0 1312 8) && w829.S1.reg .rcx == some (.ptr 0 800) && w829.S1.reg .rdi
    == some (.bin .add .W64 (.reg .rbp) (.reg .rbp)) && w829.S1.reg .rsp == some (.ptr 0 32) && w829.S1.reg .r12 ==
    some (.ptr 0 336) && w829.S1.reg .r14 == some (.ptr 0 1296) && loadSym w829.S1.mem 0 152 8 == .reg .r13 &&
    loadSym w829.S1.mem 0 856 8 == .load 0 1304 8) = true := by
  decide +kernel

theorem w829_ok3 : (loadSym w829.S1.mem 0 848 8 == .load 0 1296 8 && loadSym w829.S1.mem 0 864 8 == .load 0 1312 8
    && writesWithin w829.S1 [(0, 152, 160), (0, 848, 872)] && w829.S1.regions == [5456] && keeps w829.S2 [.rbx,
    .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] && w829.S2.reg .rax == some (.load 0 1312 8) && w829.S2.reg .rcx
    == some (.load 0 352 8) && w829.S2.reg .rdx == some (.lit 0) && w829.S2.reg .rdi == some (.bin .add .W64 (.reg
    .rbp) (.reg .rbp)) && w829.S2.reg .rsp == some (.ptr 0 32)) = true := by
  decide +kernel

theorem w829_ok4 : (w829.S2.reg .r12 == some (.load 0 1304 8) && w829.S2.reg .r14 == some (.ptr 0 1296) && loadSym
    w829.S2.mem 0 48 8 == .load 0 344 8 && loadSym w829.S2.mem 0 152 8 == .reg .r13 && loadSym w829.S2.mem 0 856 8
    == .load 0 1304 8 && loadSym w829.S2.mem 0 848 8 == .load 0 1296 8 && loadSym w829.S2.mem 0 864 8 == .load 0
    1312 8 && writesWithin w829.S2 [(0, 48, 56), (0, 152, 160), (0, 848, 872)] && w829.S2.regions == [5456] && keeps
    w829.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15]) = true := by
  decide +kernel

theorem w829_ok5 : (w829.S3.reg .rdi == some (.load 0 856 8) && w829.S3.reg .rsp == some (.ptr 0 24) && w829.S3.reg
    .r12 == some (.ptr 0 336) && w829.S3.reg .r14 == some (.ptr 0 1296) && loadSym w829.S3.mem 0 24 8 == .retAddr &&
    writesWithin w829.S3 [(0, 24, 32)] && w829.S3.regions == [5456]) = true := by
  decide +kernel


theorem w833_ok1 : (keeps w833.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] && w833.S0.reg
    .rax == some (.load 0 1312 8) && w833.S0.reg .rcx == some (.ptr 0 800) && w833.S0.reg .rsp == some (.ptr 0 32)
    && w833.S0.reg .r12 == some (.ptr 0 336) && w833.S0.reg .r14 == some (.ptr 0 1296) && loadSym w833.S0.mem 0 856
    8 == .load 0 1304 8 && loadSym w833.S0.mem 0 848 8 == .load 0 1296 8 && loadSym w833.S0.mem 0 864 8 == .load 0
    1312 8 && writesWithin w833.S0 [(0, 848, 872)]) = true := by
  decide +kernel

theorem w833_ok2 : (w833.S0.regions == [5456] && keeps w833.S1 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13,
    .r15] && w833.S1.reg .rax == some (.load 0 1312 8) && w833.S1.reg .rcx == some (.ptr 0 800) && w833.S1.reg .rdi
    == some (.bin .add .W64 (.reg .rbp) (.reg .rbp)) && w833.S1.reg .rsp == some (.ptr 0 32) && w833.S1.reg .r12 ==
    some (.ptr 0 336) && w833.S1.reg .r14 == some (.ptr 0 1296) && loadSym w833.S1.mem 0 152 8 == .reg .r13 &&
    loadSym w833.S1.mem 0 856 8 == .load 0 1304 8) = true := by
  decide +kernel

theorem w833_ok3 : (loadSym w833.S1.mem 0 848 8 == .load 0 1296 8 && loadSym w833.S1.mem 0 864 8 == .load 0 1312 8
    && writesWithin w833.S1 [(0, 152, 160), (0, 848, 872)] && w833.S1.regions == [5456] && keeps w833.S2 [.rbx,
    .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] && w833.S2.reg .rax == some (.load 0 1312 8) && w833.S2.reg .rcx
    == some (.load 0 352 8) && w833.S2.reg .rdx == some (.lit 0) && w833.S2.reg .rdi == some (.bin .add .W64 (.reg
    .rbp) (.reg .rbp)) && w833.S2.reg .rsp == some (.ptr 0 32)) = true := by
  decide +kernel

theorem w833_ok4 : (w833.S2.reg .r12 == some (.load 0 1304 8) && w833.S2.reg .r14 == some (.ptr 0 1296) && loadSym
    w833.S2.mem 0 48 8 == .load 0 344 8 && loadSym w833.S2.mem 0 152 8 == .reg .r13 && loadSym w833.S2.mem 0 856 8
    == .load 0 1304 8 && loadSym w833.S2.mem 0 848 8 == .load 0 1296 8 && loadSym w833.S2.mem 0 864 8 == .load 0
    1312 8 && writesWithin w833.S2 [(0, 48, 56), (0, 152, 160), (0, 848, 872)] && w833.S2.regions == [5456]) = true
    := by
  decide +kernel


theorem w852_ok : (csOk w852.S0 && keeps w852.S0 [.rcx, .rdi, .r8, .r9, .r10, .r11] &&
    w852.S0.reg .rax == some (.reg .rcx) && w852.S0.reg .rdx == some (.lit 0) &&
    w852.S0.reg .rsi == some (.reg .rax) && w852.S0.reg .rsp == some (.ptr 0 32) && w852.S0.mem == [] &&
    w852.S0.regions == [5456]) = true := by
  decide +kernel

theorem w856_ok1 : (keeps w856.S0 [.r8, .r9, .r10, .r11, .r12, .r14, .r15] && w856.S0.reg .rax == some (.ite (.cmp
    .ult .W64 (.reg .rsi) (.reg .rax)) (.reg .rsi) (.reg .rax)) && w856.S0.reg .rbx == some (.load 0 136 8) &&
    w856.S0.reg .rcx == some (.load 0 56 8) && w856.S0.reg .rdx == some (.lit 4) && w856.S0.reg .rsi == some (.ptr 0
    1296) && w856.S0.reg .rdi == some (.load 0 136 8) && w856.S0.reg .rbp == some (.load 0 120 8) && w856.S0.reg
    .rsp == some (.ptr 0 24) && w856.S0.reg .r13 == some (.load 0 152 8)) = true := by
  decide +kernel

theorem w856_ok2 : (loadSym w856.S0.mem 0 24 8 == .retAddr && loadSym w856.S0.mem 0 1320 8 == .lit 0 && loadSym
    w856.S0.mem 0 1312 8 == .lit 0 && loadSym w856.S0.mem 0 1304 8 == .lit 0 && loadSym w856.S0.mem 0 1296 8 == .lit
    0 && loadSym w856.S0.mem 0 1352 8 == .lit 0 && loadSym w856.S0.mem 0 1344 8 == .lit 0 && loadSym w856.S0.mem 0
    1336 8 == .lit 0 && loadSym w856.S0.mem 0 1328 8 == .lit 0 && loadSym w856.S0.mem 0 360 8 == .lit 0) = true :=
    by
  decide +kernel

theorem w856_ok3 : (loadSym w856.S0.mem 0 352 8 == .lit 0 && loadSym w856.S0.mem 0 344 8 == .lit 0 && loadSym
    w856.S0.mem 0 336 8 == .lit 0 && loadSym w856.S0.mem 0 392 8 == .lit 0 && loadSym w856.S0.mem 0 384 8 == .lit 0
    && loadSym w856.S0.mem 0 376 8 == .lit 0 && loadSym w856.S0.mem 0 368 8 == .lit 0 && writesWithin w856.S0 [(0,
    24, 32), (0, 336, 400), (0, 1296, 1360)] && w856.S0.regions == [5456] && keeps w856.S1 [.rdx, .rsi, .rdi, .r8,
    .r9, .r10, .r11, .r12, .r14, .r15]) = true := by
  decide +kernel

theorem w856_ok4 : (w856.S1.reg .rax == some (.load 0 816 8) && w856.S1.reg .rbx == some (.lit 0) && w856.S1.reg
    .rcx == some (.load 0 56 8) && w856.S1.reg .rbp == some (.load 0 120 8) && w856.S1.reg .rsp == some (.ptr 0 32)
    && w856.S1.reg .r13 == some (.bin .add .W64 (.load 0 152 8) (.ite (.cmp .ult .W64 (.load 0 152 8) (.lit 1))
    (.lit 1) (.lit 0))) && loadSym w856.S1.mem 0 152 8 == .bin .add .W64 (.load 0 152 8) (.ite (.cmp .ult .W64
    (.load 0 152 8) (.lit 1)) (.lit 1) (.lit 0)) && loadSym w856.S1.mem 0 200 8 == .load 0 816 8 && loadSym
    w856.S1.mem 0 168 8 == .load 0 808 8 && loadSym w856.S1.mem 0 144 8 == .load 0 864 8) = true := by
  decide +kernel

theorem w856_ok5 : (loadSym w856.S1.mem 0 208 8 == .load 0 856 8 && loadSym w856.S1.mem 0 216 8 == .load 0 840 8 &&
    loadSym w856.S1.mem 0 160 8 == .load 0 832 8 && loadSym w856.S1.mem 0 360 8 == .lit 0 && loadSym w856.S1.mem 0
    352 8 == .lit 0 && loadSym w856.S1.mem 0 344 8 == .lit 0 && loadSym w856.S1.mem 0 336 8 == .lit 0 && loadSym
    w856.S1.mem 0 392 8 == .lit 0 && loadSym w856.S1.mem 0 384 8 == .lit 0 && loadSym w856.S1.mem 0 376 8 == .lit 0)
    = true := by
  decide +kernel

theorem w856_ok6 : (loadSym w856.S1.mem 0 368 8 == .lit 0 && writesWithin w856.S1 [(0, 144, 176), (0, 200, 224), (0,
    336, 400)] && w856.S1.regions == [5456] && keeps w856.S2 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13,
    .r14, .r15] && w856.S2.reg .rax == some (.ite (.cmp .ult .W64 (.reg .rsi) (.reg .rax)) (.reg .rsi) (.reg .rax))
    && w856.S2.reg .rcx == some (.load 0 56 8) && w856.S2.reg .rdi == some (.load 0 48 8) && w856.S2.reg .rbp ==
    some (.load 0 120 8) && w856.S2.reg .rsp == some (.ptr 0 24) && loadSym w856.S2.mem 0 24 8 == .retAddr) = true
    := by
  decide +kernel

theorem w856_ok7 : (writesWithin w856.S2 [(0, 24, 32)] && w856.S2.regions == [5456] && keeps w856.S3 [.rbx, .rdx,
    .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w856.S3.reg .rax == some (.ite (.cmp .ult .W64
    (.reg .rsi) (.reg .rax)) (.reg .rsi) (.reg .rax)) && w856.S3.reg .rcx == some (.load 0 56 8) && w856.S3.reg .rsp
    == some (.ptr 0 32) && w856.S3.reg .r13 == some (.load 0 120 8) && w856.S3.mem == [] && w856.S3.regions ==
    [5456] && keeps w856.S4 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12]) = true := by
  decide +kernel

theorem w856_ok8 : (w856.S4.reg .rax == some (.ite (.cmp .ult .W64 (.reg .rsi) (.reg .rax)) (.reg .rsi) (.reg .rax))
    && w856.S4.reg .rbx == some (.bin .shl .W64 (.reg .rbx) (.lit 12)) && w856.S4.reg .rcx == some (.bin .add .W64
    (.bin .shl .W64 (.reg .rbx) (.lit 12)) (.bin .shl .W64 (.load 0 56 8) (.lit 5))) && w856.S4.reg .rbp == some
    (.bin .shl .W64 (.load 0 120 8) (.lit 4)) && w856.S4.reg .rsp == some (.ptr 0 32) && w856.S4.reg .r13 == some
    (.load 0 120 8) && w856.S4.reg .r14 == some (.lit 0) && w856.S4.reg .r15 == some (.load 0 48 8) && w856.S4.mem
    == [] && w856.S4.regions == [5456]) = true := by
  decide +kernel


theorem w871_ok1 : (keeps w871.S0 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] && w871.S0.reg .rbx == some
    (.reg .rcx) && w871.S0.reg .rdx == some (.reg .rbp) && w871.S0.reg .rsi == some (.reg .r15) && w871.S0.reg .rdi
    == some (.reg .r12) && w871.S0.reg .rsp == some (.ptr 0 24) && w871.S0.reg .r13 == some (.reg .rax) &&
    w871.S0.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && loadSym w871.S0.mem 0 24 8 == .retAddr &&
    writesWithin w871.S0 [(0, 24, 32)]) = true := by
  decide +kernel

theorem w871_ok2 : (w871.S0.regions == [5456]) = true := by
  decide +kernel


theorem w879_ok1 : (csOk w879.S0 && keeps w879.S0 [.rax, .r10, .r11] && w879.S0.reg .rcx == some (.lit 1) &&
    w879.S0.reg .rdx == some (.lit 0) && w879.S0.reg .rsi == some (.load 0 120 8) && w879.S0.reg .rdi == some (.reg
    .r12) && w879.S0.reg .rsp == some (.ptr 0 24) && w879.S0.reg .r8 == some (.bin .add .W64 (.reg .r15) (.reg
    .rbp)) && w879.S0.reg .r9 == some (.load 0 120 8) && loadSym w879.S0.mem 0 24 8 == .retAddr) = true := by
  decide +kernel

theorem w879_ok2 : (writesWithin w879.S0 [(0, 24, 32)] && w879.S0.regions == [5456]) = true := by
  decide +kernel


end

end X86.Pilot.StackOpenWalksW4
