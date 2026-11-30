module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym

/-!
# `stack_open::open`: the walks from directives 496 to 547

From `scripts/walkgen.py Stack_open_open` (its draft's walks starting in this range, the cuts of the whole function).
Region 0 is the stack, 5456 bytes up to the return address's end (the body's RSP, `B m`, at 32), each walk's decided
check (`wI_ok`) its leaves' registers, writes and regions.
-/

namespace X86.Pilot.StackOpenWalksW2

open X86.Sym X86.Code.F.Stack_open_open

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w496` from directive 496, `movq 688(%rsp), %rax`; regions 1 at `.load 0 184 8`, 2 at `.load 0 312 8`. -/
def S496 : SState := (((init [5456, 16, 8] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 184 8) 1
    0).withAlias (.load 0 312 8) 2 0
/-- Walk `w508` from directive 508, `.LStack_open_open_62:`; regions 1 at `.reg .rbp`. -/
def S508 : SState := ((init [5456, 16] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rbp) 1 0
/-- Walk `w519` from directive 519, `addq $16, %rbp`; regions 1 at `.reg .r13` -8, 2 at `.load 0 184 8`, 3 at
`.load 0 312 8`. -/
def S519 : SState := ((((init [5456, 16, 16, 8] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r13) 1
    8).withAlias (.load 0 184 8) 2 0).withAlias (.load 0 312 8) 3 0
/-- Walk `w530` from directive 530, `.LStack_open_open_66:`; regions 1 at `.load 0 184 8`, 2 at `.load 0 312 8`. -/
def S530 : SState := (((init [5456, 16, 8] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 184 8) 1
    0).withAlias (.load 0 312 8) 2 0
/-- Walk `w547` from directive 547, `.LStack_open_open_87:`; regions 1 at `.bin .add .W64 (.load 0 168 8) (.bin
.shl .W64 (.reg .rdx) (.lit 4))`, 2 at `.bin .add .W64 (.load 0 176 8) (.bin .mul .W64 (.bin .add .W64 (.reg
.rdx) (.bin .mul .W64 (.reg .rdx) (.lit 2))) (.lit 8))`. -/
def S547 : SState := (((init [5456, 16, 24] [(.r13, .ptr 0 720), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin
    .add .W64 (.load 0 168 8) (.bin .shl .W64 (.reg .rdx) (.lit 4))) 1 0).withAlias (.bin .add .W64 (.load 0 176 8)
    (.bin .mul .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rdx) (.lit 2))) (.lit 8))) 2 0

sym_walk w496 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 496 S496
sym_walk w508 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 508 S508
sym_walk w519 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 519 S519
sym_walk w530 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 530 S530
sym_walk w547 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 547 S547

theorem w496_ok1 : (keeps w496.S0 [.rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w496.S0.reg .rax == some (.load 0 88 8) && w496.S0.reg .rbx == some (.load 0 736 8) && w496.S0.reg .rdx == some
    (.bin .add .W64 (.load 0 88 8) (.lit 1)) && w496.S0.reg .rsp == some (.ptr 0 32) && loadSym w496.S0.mem 0 80 8
    == .bin .add .W64 (.load 0 80 8) (.lit 1) && loadSym w496.S0.mem 0 96 8 == .bin .add .W64 (.lit 16) (.load 0 96
    8) && loadSym w496.S0.mem 0 72 8 == .load 0 728 8 && loadSym w496.S0.mem 0 104 8 == .load 0 720 8 &&
    writesWithin w496.S0 [(0, 72, 88), (0, 96, 112)]) = true := by
  decide +kernel

theorem w496_ok2 : (w496.S0.regions == [5456, 16, 8] && keeps w496.S1 [.rbp, .r10, .r11, .r12, .r13, .r15] &&
    w496.S1.reg .rax == some (.load 0 408 8) && w496.S1.reg .rbx == some (.load 0 736 8) && w496.S1.reg .rcx == some
    (.load 0 352 8) && w496.S1.reg .rdx == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0
    408 8)) (.lit 63))) && w496.S1.reg .rsi == some (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)) &&
    w496.S1.reg .rdi == some (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc
    .W32 (.load 0 408 8)) (.lit 63))) (.lit 1152921504606846976)) (.lit 1)) && w496.S1.reg .rsp == some (.ptr 0 32)
    && w496.S1.reg .r8 == some (.load 0 192 8)) = true := by
  decide +kernel

theorem w496_ok3 : (w496.S1.reg .r9 == some (.load 0 608 8) && w496.S1.reg .r14 == some (.load 0 400 8) && loadSym
    w496.S1.mem 0 1144 8 == .load 0 600 8 && loadSym w496.S1.mem 0 1136 8 == .load 0 592 8 && loadSym w496.S1.mem 0
    1208 8 == .load 0 384 8 && loadSym w496.S1.mem 0 1200 8 == .load 0 376 8 && loadSym w496.S1.mem 0 1192 8 ==
    .load 0 368 8 && loadSym w496.S1.mem 0 1184 8 == .load 0 360 8 && loadSym w496.S1.mem 0 1216 8 == .load 0 392 8
    && loadSym w496.S1.mem 0 1128 8 == .load 0 344 8) = true := by
  decide +kernel

theorem w496_ok4 : (loadSym w496.S1.mem 0 1120 8 == .load 0 336 8 && loadSym w496.S1.mem 0 80 8 == .bin .add .W64
    (.load 0 80 8) (.lit 1) && loadSym w496.S1.mem 0 96 8 == .bin .add .W64 (.lit 16) (.load 0 96 8) && loadSym
    w496.S1.mem 0 72 8 == .load 0 728 8 && loadSym w496.S1.mem 0 104 8 == .load 0 720 8 && writesWithin w496.S1 [(0,
    72, 88), (0, 96, 112), (0, 1120, 1152), (0, 1184, 1224)] && w496.S1.regions == [5456, 16, 8] && keeps w496.S2
    [.rbp, .r10, .r11, .r12, .r13, .r15] && w496.S2.reg .rax == some (.load 0 408 8) && w496.S2.reg .rbx == some
    (.load 0 736 8)) = true := by
  decide +kernel

theorem w496_ok5 : (w496.S2.reg .rcx == some (.load 0 352 8) && w496.S2.reg .rdx == some (.bin .shl .W64 (.lit 1)
    (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) && w496.S2.reg .rsi == some (.bin .shr .W64 (.load
    0 192 8) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) && w496.S2.reg .rdi == some (.bin .mul
    .W64 (.bin .add .W64 (.load 0 352 8) (.bin .shl .W64 (.load 0 400 8) (.lit 7))) (.bin .shr .W64 (.load 0 192 8)
    (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)))) && w496.S2.reg .rsp == some (.ptr 0 32) &&
    w496.S2.reg .r8 == some (.load 0 192 8) && w496.S2.reg .r9 == some (.load 0 608 8) && w496.S2.reg .r14 == some
    (.load 0 400 8) && loadSym w496.S2.mem 0 1144 8 == .load 0 600 8 && loadSym w496.S2.mem 0 1136 8 == .load 0 592
    8) = true := by
  decide +kernel

theorem w496_ok6 : (loadSym w496.S2.mem 0 1208 8 == .load 0 384 8 && loadSym w496.S2.mem 0 1200 8 == .load 0 376 8
    && loadSym w496.S2.mem 0 1192 8 == .load 0 368 8 && loadSym w496.S2.mem 0 1184 8 == .load 0 360 8 && loadSym
    w496.S2.mem 0 1216 8 == .load 0 392 8 && loadSym w496.S2.mem 0 1128 8 == .load 0 344 8 && loadSym w496.S2.mem 0
    1120 8 == .load 0 336 8 && loadSym w496.S2.mem 0 80 8 == .bin .add .W64 (.load 0 80 8) (.lit 1) && loadSym
    w496.S2.mem 0 96 8 == .bin .add .W64 (.lit 16) (.load 0 96 8) && loadSym w496.S2.mem 0 72 8 == .load 0 728 8) =
    true := by
  decide +kernel

theorem w496_ok7 : (loadSym w496.S2.mem 0 104 8 == .load 0 720 8 && writesWithin w496.S2 [(0, 72, 88), (0, 96, 112),
    (0, 1120, 1152), (0, 1184, 1224)] && w496.S2.regions == [5456, 16, 8] && keeps w496.S3 [.rbp, .r10, .r11, .r12,
    .r13, .r15] && w496.S3.reg .rax == some (.lit 0) && w496.S3.reg .rbx == some (.load 0 736 8) && w496.S3.reg .rcx
    == some (.lit 8) && w496.S3.reg .rdx == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0
    408 8)) (.lit 63))) && w496.S3.reg .rsi == some (.bin .shr .W64 (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32
    (.load 0 408 8)) (.lit 63))) && w496.S3.reg .rdi == some (.bin .mul .W64 (.bin .add .W64 (.load 0 352 8) (.bin
    .shl .W64 (.load 0 400 8) (.lit 7))) (.bin .shr .W64 (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32 (.load 0
    408 8)) (.lit 63))))) = true := by
  decide +kernel

theorem w496_ok8 : (w496.S3.reg .rsp == some (.ptr 0 32) && w496.S3.reg .r8 == some (.load 0 192 8) && w496.S3.reg
    .r9 == some (.load 0 608 8) && w496.S3.reg .r14 == some (.load 0 400 8) && loadSym w496.S3.mem 0 864 8 == .lit 0
    && loadSym w496.S3.mem 0 856 8 == .lit 8 && loadSym w496.S3.mem 0 848 8 == .lit 0 && loadSym w496.S3.mem 0 840 8
    == .lit 0 && loadSym w496.S3.mem 0 832 8 == .lit 8 && loadSym w496.S3.mem 0 824 8 == .lit 0) = true := by
  decide +kernel

theorem w496_ok9 : (loadSym w496.S3.mem 0 904 8 == .bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0
    408 8)) (.lit 63)) && loadSym w496.S3.mem 0 896 8 == .load 0 192 8 && loadSym w496.S3.mem 0 888 8 == .load 1 8 8
    && loadSym w496.S3.mem 0 880 8 == .load 1 0 8 && loadSym w496.S3.mem 0 872 8 == .lit 18446744073709551615 &&
    loadSym w496.S3.mem 0 816 8 == .load 0 608 8 && loadSym w496.S3.mem 0 808 8 == .load 0 600 8 && loadSym
    w496.S3.mem 0 800 8 == .load 0 592 8 && loadSym w496.S3.mem 0 792 8 == .load 0 408 8 && loadSym w496.S3.mem 0
    784 8 == .load 0 400 8) = true := by
  decide +kernel

theorem w496_ok10 : (loadSym w496.S3.mem 0 776 8 == .load 0 392 8 && loadSym w496.S3.mem 0 768 8 == .load 0 384 8 &&
    loadSym w496.S3.mem 0 760 8 == .load 0 376 8 && loadSym w496.S3.mem 0 752 8 == .load 0 368 8 && loadSym
    w496.S3.mem 0 744 8 == .load 0 360 8 && loadSym w496.S3.mem 0 736 8 == .load 0 352 8 && loadSym w496.S3.mem 0
    728 8 == .load 0 344 8 && loadSym w496.S3.mem 0 720 8 == .load 0 336 8 && loadSym w496.S3.mem 0 1144 8 == .load
    0 600 8 && loadSym w496.S3.mem 0 1136 8 == .load 0 592 8) = true := by
  decide +kernel

theorem w496_ok11 : (loadSym w496.S3.mem 0 1208 8 == .load 0 384 8 && loadSym w496.S3.mem 0 1200 8 == .load 0 376 8
    && loadSym w496.S3.mem 0 1192 8 == .load 0 368 8 && loadSym w496.S3.mem 0 1184 8 == .load 0 360 8 && loadSym
    w496.S3.mem 0 1216 8 == .load 0 392 8 && loadSym w496.S3.mem 0 1128 8 == .load 0 344 8 && loadSym w496.S3.mem 0
    1120 8 == .load 0 336 8 && loadSym w496.S3.mem 0 80 8 == .bin .add .W64 (.load 0 80 8) (.lit 1) && loadSym
    w496.S3.mem 0 96 8 == .bin .add .W64 (.lit 16) (.load 0 96 8) && loadSym w496.S3.mem 0 72 8 == .load 0 728 8) =
    true := by
  decide +kernel

theorem w496_ok12 : (loadSym w496.S3.mem 0 104 8 == .load 0 720 8 && writesWithin w496.S3 [(0, 72, 88), (0, 96,
    112), (0, 720, 912), (0, 1120, 1152), (0, 1184, 1224)] && w496.S3.regions == [5456, 16, 8] && keeps w496.S4
    [.rbp, .r10, .r11, .r12, .r13, .r15] && w496.S4.reg .rax == some (.load 2 0 8) && w496.S4.reg .rbx == some
    (.load 0 736 8) && w496.S4.reg .rcx == some (.lit 8) && w496.S4.reg .rdx == some (.lit 192) && w496.S4.reg .rsi
    == some (.ptr 0 720) && w496.S4.reg .rdi == some (.ptr 0 336)) = true := by
  decide +kernel

theorem w496_ok13 : (w496.S4.reg .rsp == some (.ptr 0 24) && w496.S4.reg .r8 == some (.load 0 192 8) && w496.S4.reg
    .r9 == some (.load 0 608 8) && w496.S4.reg .r14 == some (.load 0 400 8) && loadSym w496.S4.mem 0 24 8 ==
    .retAddr && loadSym w496.S4.mem 0 192 8 == .load 2 0 8 && loadSym w496.S4.mem 0 864 8 == .lit 0 && loadSym
    w496.S4.mem 0 856 8 == .lit 8 && loadSym w496.S4.mem 0 848 8 == .lit 0 && loadSym w496.S4.mem 0 840 8 == .lit 0)
    = true := by
  decide +kernel

theorem w496_ok14 : (loadSym w496.S4.mem 0 832 8 == .lit 8 && loadSym w496.S4.mem 0 824 8 == .lit 0 && loadSym
    w496.S4.mem 0 904 8 == .bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)) &&
    loadSym w496.S4.mem 0 896 8 == .load 0 192 8 && loadSym w496.S4.mem 0 888 8 == .load 1 8 8 && loadSym
    w496.S4.mem 0 880 8 == .load 1 0 8 && loadSym w496.S4.mem 0 872 8 == .lit 18446744073709551615 && loadSym
    w496.S4.mem 0 816 8 == .load 0 608 8 && loadSym w496.S4.mem 0 808 8 == .load 0 600 8 && loadSym w496.S4.mem 0
    800 8 == .load 0 592 8) = true := by
  decide +kernel

theorem w496_ok15 : (loadSym w496.S4.mem 0 792 8 == .load 0 408 8 && loadSym w496.S4.mem 0 784 8 == .load 0 400 8 &&
    loadSym w496.S4.mem 0 776 8 == .load 0 392 8 && loadSym w496.S4.mem 0 768 8 == .load 0 384 8 && loadSym
    w496.S4.mem 0 760 8 == .load 0 376 8 && loadSym w496.S4.mem 0 752 8 == .load 0 368 8 && loadSym w496.S4.mem 0
    744 8 == .load 0 360 8 && loadSym w496.S4.mem 0 736 8 == .load 0 352 8 && loadSym w496.S4.mem 0 728 8 == .load 0
    344 8 && loadSym w496.S4.mem 0 720 8 == .load 0 336 8) = true := by
  decide +kernel

theorem w496_ok16 : (loadSym w496.S4.mem 0 1144 8 == .load 0 600 8 && loadSym w496.S4.mem 0 1136 8 == .load 0 592 8
    && loadSym w496.S4.mem 0 1208 8 == .load 0 384 8 && loadSym w496.S4.mem 0 1200 8 == .load 0 376 8 && loadSym
    w496.S4.mem 0 1192 8 == .load 0 368 8 && loadSym w496.S4.mem 0 1184 8 == .load 0 360 8 && loadSym w496.S4.mem 0
    1216 8 == .load 0 392 8 && loadSym w496.S4.mem 0 1128 8 == .load 0 344 8 && loadSym w496.S4.mem 0 1120 8 ==
    .load 0 336 8 && loadSym w496.S4.mem 0 80 8 == .bin .add .W64 (.load 0 80 8) (.lit 1)) = true := by
  decide +kernel

theorem w496_ok17 : (loadSym w496.S4.mem 0 96 8 == .bin .add .W64 (.lit 16) (.load 0 96 8) && loadSym w496.S4.mem 0
    72 8 == .load 0 728 8 && loadSym w496.S4.mem 0 104 8 == .load 0 720 8 && writesWithin w496.S4 [(0, 24, 32), (0,
    72, 88), (0, 96, 112), (0, 192, 200), (0, 720, 912), (0, 1120, 1152), (0, 1184, 1224)] && w496.S4.regions ==
    [5456, 16, 8] && keeps w496.S5 [.rbp, .r10, .r11, .r13] && w496.S5.reg .rax == some (.load 2 0 8) && w496.S5.reg
    .rbx == some (.load 0 736 8) && w496.S5.reg .rcx == some (.lit 8) && w496.S5.reg .rdx == some (.bin .shl .W64
    (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)))) = true := by
  decide +kernel

theorem w496_ok18 : (w496.S5.reg .rsi == some (.bin .shr .W64 (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32
    (.load 0 408 8)) (.lit 63))) && w496.S5.reg .rdi == some (.bin .mul .W64 (.bin .add .W64 (.load 0 352 8) (.bin
    .shl .W64 (.load 0 400 8) (.lit 7))) (.bin .shr .W64 (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32 (.load 0
    408 8)) (.lit 63)))) && w496.S5.reg .rsp == some (.ptr 0 32) && w496.S5.reg .r8 == some (.load 0 192 8) &&
    w496.S5.reg .r9 == some (.load 0 608 8) && w496.S5.reg .r12 == some (.ptr 0 336) && w496.S5.reg .r14 == some
    (.ptr 0 872) && w496.S5.reg .r15 == some (.lit 0) && loadSym w496.S5.mem 0 192 8 == .load 2 0 8 && loadSym
    w496.S5.mem 0 864 8 == .lit 0) = true := by
  decide +kernel

theorem w496_ok19 : (loadSym w496.S5.mem 0 856 8 == .lit 8 && loadSym w496.S5.mem 0 848 8 == .lit 0 && loadSym
    w496.S5.mem 0 840 8 == .lit 0 && loadSym w496.S5.mem 0 832 8 == .lit 8 && loadSym w496.S5.mem 0 824 8 == .lit 0
    && loadSym w496.S5.mem 0 904 8 == .bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8))
    (.lit 63)) && loadSym w496.S5.mem 0 896 8 == .load 0 192 8 && loadSym w496.S5.mem 0 888 8 == .load 1 8 8 &&
    loadSym w496.S5.mem 0 880 8 == .load 1 0 8 && loadSym w496.S5.mem 0 872 8 == .lit 18446744073709551615) = true
    := by
  decide +kernel

theorem w496_ok20 : (loadSym w496.S5.mem 0 816 8 == .load 0 608 8 && loadSym w496.S5.mem 0 808 8 == .load 0 600 8 &&
    loadSym w496.S5.mem 0 800 8 == .load 0 592 8 && loadSym w496.S5.mem 0 792 8 == .load 0 408 8 && loadSym
    w496.S5.mem 0 784 8 == .load 0 400 8 && loadSym w496.S5.mem 0 776 8 == .load 0 392 8 && loadSym w496.S5.mem 0
    768 8 == .load 0 384 8 && loadSym w496.S5.mem 0 760 8 == .load 0 376 8 && loadSym w496.S5.mem 0 752 8 == .load 0
    368 8 && loadSym w496.S5.mem 0 744 8 == .load 0 360 8) = true := by
  decide +kernel

theorem w496_ok21 : (loadSym w496.S5.mem 0 736 8 == .load 0 352 8 && loadSym w496.S5.mem 0 728 8 == .load 0 344 8 &&
    loadSym w496.S5.mem 0 720 8 == .load 0 336 8 && loadSym w496.S5.mem 0 1144 8 == .load 0 600 8 && loadSym
    w496.S5.mem 0 1136 8 == .load 0 592 8 && loadSym w496.S5.mem 0 1208 8 == .load 0 384 8 && loadSym w496.S5.mem 0
    1200 8 == .load 0 376 8 && loadSym w496.S5.mem 0 1192 8 == .load 0 368 8 && loadSym w496.S5.mem 0 1184 8 ==
    .load 0 360 8 && loadSym w496.S5.mem 0 1216 8 == .load 0 392 8) = true := by
  decide +kernel

theorem w496_ok22 : (loadSym w496.S5.mem 0 1128 8 == .load 0 344 8 && loadSym w496.S5.mem 0 1120 8 == .load 0 336 8
    && loadSym w496.S5.mem 0 80 8 == .bin .add .W64 (.load 0 80 8) (.lit 1) && loadSym w496.S5.mem 0 96 8 == .bin
    .add .W64 (.lit 16) (.load 0 96 8) && loadSym w496.S5.mem 0 72 8 == .load 0 728 8 && loadSym w496.S5.mem 0 104 8
    == .load 0 720 8 && writesWithin w496.S5 [(0, 72, 88), (0, 96, 112), (0, 192, 200), (0, 720, 912), (0, 1120,
    1152), (0, 1184, 1224)] && w496.S5.regions == [5456, 16, 8] && keeps w496.S6 [.rcx, .rsi, .rdi, .rbp, .r8, .r9,
    .r10, .r11, .r12, .r14] && w496.S6.reg .rax == some (.load 0 608 8)) = true := by
  decide +kernel

theorem w496_ok23 : (w496.S6.reg .rbx == some (.load 0 736 8) && w496.S6.reg .rdx == some (.lit 0) && w496.S6.reg
    .rsp == some (.ptr 0 32) && w496.S6.reg .r13 == some (.ptr 0 720) && w496.S6.reg .r15 == some (.load 0 152 8) &&
    loadSym w496.S6.mem 0 80 8 == .load 0 608 8 && loadSym w496.S6.mem 0 96 8 == .load 0 600 8 && loadSym
    w496.S6.mem 0 72 8 == .load 0 728 8 && loadSym w496.S6.mem 0 104 8 == .load 0 720 8 && writesWithin w496.S6 [(0,
    72, 88), (0, 96, 112)]) = true := by
  decide +kernel

theorem w496_ok24 : (w496.S6.regions == [5456, 16, 8] && keeps w496.S7 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10,
    .r11, .r12, .r13, .r14, .r15] && w496.S7.reg .rax == some (.load 0 728 8) && w496.S7.reg .rbx == some (.load 0
    736 8) && w496.S7.reg .rdi == some (.load 0 728 8) && w496.S7.reg .rsp == some (.ptr 0 24) && loadSym
    w496.S7.mem 0 24 8 == .retAddr && loadSym w496.S7.mem 0 72 8 == .load 0 728 8 && loadSym w496.S7.mem 0 104 8 ==
    .load 0 720 8 && writesWithin w496.S7 [(0, 24, 32), (0, 72, 80), (0, 104, 112)]) = true := by
  decide +kernel

theorem w496_ok25 : (w496.S7.regions == [5456, 16, 8] && keeps w496.S8 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10,
    .r11, .r14, .r15] && w496.S8.reg .rax == some (.load 0 728 8) && w496.S8.reg .rbx == some (.bin .add .W64 (.load
    0 728 8) (.bin .shl .W64 (.load 0 736 8) (.lit 4))) && w496.S8.reg .rbp == some (.load 0 728 8) && w496.S8.reg
    .rsp == some (.ptr 0 32) && w496.S8.reg .r12 == some (.load 0 80 8) && w496.S8.reg .r13 == some (.load 0 96 8)
    && loadSym w496.S8.mem 0 72 8 == .load 0 728 8 && loadSym w496.S8.mem 0 104 8 == .load 0 720 8) = true := by
  decide +kernel

theorem w496_ok26 : (writesWithin w496.S8 [(0, 72, 80), (0, 104, 112)] && w496.S8.regions == [5456, 16, 8]) = true
    := by
  decide +kernel


theorem w508_ok1 : (keeps w508.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15]
    && w508.S0.reg .rsp == some (.ptr 0 32) && w508.S0.reg .r12 == some (.bin .add .W64 (.load 0 112 8) (.reg .r12))
    && w508.S0.mem == [] && w508.S0.regions == [5456, 16] && keeps w508.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13,
    .r15] && w508.S1.reg .rax == some (.load 0 48 8) && w508.S1.reg .rcx == some (.load 1 8 8) && w508.S1.reg .rdx
    == some (.load 1 0 8) && w508.S1.reg .rsi == some (.reg .r15)) = true := by
  decide +kernel

theorem w508_ok2 : (w508.S1.reg .rdi == some (.load 0 40 8) && w508.S1.reg .rsp == some (.ptr 0 24) && w508.S1.reg
    .r12 == some (.bin .add .W64 (.load 0 112 8) (.reg .r12)) && w508.S1.reg .r14 == some (.bin .add .W64 (.load 0
    48 8) (.reg .r13)) && loadSym w508.S1.mem 0 24 8 == .retAddr && writesWithin w508.S1 [(0, 24, 32)] &&
    w508.S1.regions == [5456, 16]) = true := by
  decide +kernel


theorem w519_ok1 : (keeps w519.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w519.S0.reg .rbp == some (.bin .add .W64 (.lit 16) (.reg .rbp)) && w519.S0.reg .rsp == some (.ptr 0 32) &&
    w519.S0.reg .r13 == some (.reg .r14) && loadSym w519.S0.mem 1 8 8 == .reg .rdx && loadSym w519.S0.mem 1 0 8 ==
    .reg .rax && writesWithin w519.S0 [(1, 0, 16)] && w519.S0.regions == [5456, 16, 16, 8] && keeps w519.S1 [.rbx,
    .rcx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w519.S1.reg .rax == some (.load 0 88 8)) = true :=
    by
  decide +kernel

theorem w519_ok2 : (w519.S1.reg .rdx == some (.bin .add .W64 (.load 0 88 8) (.lit 1)) && w519.S1.reg .rbp == some
    (.bin .add .W64 (.lit 16) (.reg .rbp)) && w519.S1.reg .rsp == some (.ptr 0 32) && w519.S1.reg .r13 == some (.reg
    .r14) && loadSym w519.S1.mem 0 80 8 == .bin .add .W64 (.load 0 80 8) (.lit 1) && loadSym w519.S1.mem 0 96 8 ==
    .bin .add .W64 (.lit 16) (.load 0 96 8) && loadSym w519.S1.mem 1 8 8 == .reg .rdx && loadSym w519.S1.mem 1 0 8
    == .reg .rax && writesWithin w519.S1 [(0, 80, 88), (0, 96, 104), (1, 0, 16)] && w519.S1.regions == [5456, 16,
    16, 8]) = true := by
  decide +kernel

theorem w519_ok3 : (keeps w519.S2 [.rbx, .r10, .r11, .r12, .r15] && w519.S2.reg .rax == some (.load 0 408 8) &&
    w519.S2.reg .rcx == some (.load 0 352 8) && w519.S2.reg .rdx == some (.bin .shl .W64 (.lit 1) (.bin .and .W32
    (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) && w519.S2.reg .rsi == some (.bin .and .W32 (.un .trunc .W32
    (.load 0 408 8)) (.lit 63)) && w519.S2.reg .rdi == some (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1)
    (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) (.lit 1152921504606846976)) (.lit 1)) &&
    w519.S2.reg .rbp == some (.bin .add .W64 (.lit 16) (.reg .rbp)) && w519.S2.reg .rsp == some (.ptr 0 32) &&
    w519.S2.reg .r8 == some (.load 0 192 8) && w519.S2.reg .r9 == some (.load 0 608 8)) = true := by
  decide +kernel

theorem w519_ok4 : (w519.S2.reg .r13 == some (.reg .r14) && w519.S2.reg .r14 == some (.load 0 400 8) && loadSym
    w519.S2.mem 0 1144 8 == .load 0 600 8 && loadSym w519.S2.mem 0 1136 8 == .load 0 592 8 && loadSym w519.S2.mem 0
    1208 8 == .load 0 384 8 && loadSym w519.S2.mem 0 1200 8 == .load 0 376 8 && loadSym w519.S2.mem 0 1192 8 ==
    .load 0 368 8 && loadSym w519.S2.mem 0 1184 8 == .load 0 360 8 && loadSym w519.S2.mem 0 1216 8 == .load 0 392 8
    && loadSym w519.S2.mem 0 1128 8 == .load 0 344 8) = true := by
  decide +kernel

theorem w519_ok5 : (loadSym w519.S2.mem 0 1120 8 == .load 0 336 8 && loadSym w519.S2.mem 0 80 8 == .bin .add .W64
    (.load 0 80 8) (.lit 1) && loadSym w519.S2.mem 0 96 8 == .bin .add .W64 (.lit 16) (.load 0 96 8) && loadSym
    w519.S2.mem 1 8 8 == .reg .rdx && loadSym w519.S2.mem 1 0 8 == .reg .rax && writesWithin w519.S2 [(0, 80, 88),
    (0, 96, 104), (0, 1120, 1152), (0, 1184, 1224), (1, 0, 16)] && w519.S2.regions == [5456, 16, 16, 8] && keeps
    w519.S3 [.rbx, .r10, .r11, .r12, .r15] && w519.S3.reg .rax == some (.load 0 408 8) && w519.S3.reg .rcx == some
    (.load 0 352 8)) = true := by
  decide +kernel

theorem w519_ok6 : (w519.S3.reg .rdx == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408
    8)) (.lit 63))) && w519.S3.reg .rsi == some (.bin .shr .W64 (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32
    (.load 0 408 8)) (.lit 63))) && w519.S3.reg .rdi == some (.bin .mul .W64 (.bin .add .W64 (.load 0 352 8) (.bin
    .shl .W64 (.load 0 400 8) (.lit 7))) (.bin .shr .W64 (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32 (.load 0
    408 8)) (.lit 63)))) && w519.S3.reg .rbp == some (.bin .add .W64 (.lit 16) (.reg .rbp)) && w519.S3.reg .rsp ==
    some (.ptr 0 32) && w519.S3.reg .r8 == some (.load 0 192 8) && w519.S3.reg .r9 == some (.load 0 608 8) &&
    w519.S3.reg .r13 == some (.reg .r14) && w519.S3.reg .r14 == some (.load 0 400 8) && loadSym w519.S3.mem 0 1144 8
    == .load 0 600 8) = true := by
  decide +kernel

theorem w519_ok7 : (loadSym w519.S3.mem 0 1136 8 == .load 0 592 8 && loadSym w519.S3.mem 0 1208 8 == .load 0 384 8
    && loadSym w519.S3.mem 0 1200 8 == .load 0 376 8 && loadSym w519.S3.mem 0 1192 8 == .load 0 368 8 && loadSym
    w519.S3.mem 0 1184 8 == .load 0 360 8 && loadSym w519.S3.mem 0 1216 8 == .load 0 392 8 && loadSym w519.S3.mem 0
    1128 8 == .load 0 344 8 && loadSym w519.S3.mem 0 1120 8 == .load 0 336 8 && loadSym w519.S3.mem 0 80 8 == .bin
    .add .W64 (.load 0 80 8) (.lit 1) && loadSym w519.S3.mem 0 96 8 == .bin .add .W64 (.lit 16) (.load 0 96 8)) =
    true := by
  decide +kernel

theorem w519_ok8 : (loadSym w519.S3.mem 1 8 8 == .reg .rdx && loadSym w519.S3.mem 1 0 8 == .reg .rax && writesWithin
    w519.S3 [(0, 80, 88), (0, 96, 104), (0, 1120, 1152), (0, 1184, 1224), (1, 0, 16)] && w519.S3.regions == [5456,
    16, 16, 8] && keeps w519.S4 [.rbx, .r10, .r11, .r12, .r15] && w519.S4.reg .rax == some (.lit 0) && w519.S4.reg
    .rcx == some (.lit 8) && w519.S4.reg .rdx == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32
    (.load 0 408 8)) (.lit 63))) && w519.S4.reg .rsi == some (.bin .shr .W64 (.load 0 192 8) (.bin .and .W32 (.un
    .trunc .W32 (.load 0 408 8)) (.lit 63))) && w519.S4.reg .rdi == some (.bin .mul .W64 (.bin .add .W64 (.load 0
    352 8) (.bin .shl .W64 (.load 0 400 8) (.lit 7))) (.bin .shr .W64 (.load 0 192 8) (.bin .and .W32 (.un .trunc
    .W32 (.load 0 408 8)) (.lit 63))))) = true := by
  decide +kernel

theorem w519_ok9 : (w519.S4.reg .rbp == some (.bin .add .W64 (.lit 16) (.reg .rbp)) && w519.S4.reg .rsp == some
    (.ptr 0 32) && w519.S4.reg .r8 == some (.load 0 192 8) && w519.S4.reg .r9 == some (.load 0 608 8) && w519.S4.reg
    .r13 == some (.reg .r14) && w519.S4.reg .r14 == some (.load 0 400 8) && loadSym w519.S4.mem 0 864 8 == .lit 0 &&
    loadSym w519.S4.mem 0 856 8 == .lit 8 && loadSym w519.S4.mem 0 848 8 == .lit 0 && loadSym w519.S4.mem 0 840 8 ==
    .lit 0) = true := by
  decide +kernel

theorem w519_ok10 : (loadSym w519.S4.mem 0 832 8 == .lit 8 && loadSym w519.S4.mem 0 824 8 == .lit 0 && loadSym
    w519.S4.mem 0 904 8 == .bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)) &&
    loadSym w519.S4.mem 0 896 8 == .load 0 192 8 && loadSym w519.S4.mem 0 888 8 == .load 2 8 8 && loadSym
    w519.S4.mem 0 880 8 == .load 2 0 8 && loadSym w519.S4.mem 0 872 8 == .lit 18446744073709551615 && loadSym
    w519.S4.mem 0 816 8 == .load 0 608 8 && loadSym w519.S4.mem 0 808 8 == .load 0 600 8 && loadSym w519.S4.mem 0
    800 8 == .load 0 592 8) = true := by
  decide +kernel

theorem w519_ok11 : (loadSym w519.S4.mem 0 792 8 == .load 0 408 8 && loadSym w519.S4.mem 0 784 8 == .load 0 400 8 &&
    loadSym w519.S4.mem 0 776 8 == .load 0 392 8 && loadSym w519.S4.mem 0 768 8 == .load 0 384 8 && loadSym
    w519.S4.mem 0 760 8 == .load 0 376 8 && loadSym w519.S4.mem 0 752 8 == .load 0 368 8 && loadSym w519.S4.mem 0
    744 8 == .load 0 360 8 && loadSym w519.S4.mem 0 736 8 == .load 0 352 8 && loadSym w519.S4.mem 0 728 8 == .load 0
    344 8 && loadSym w519.S4.mem 0 720 8 == .load 0 336 8) = true := by
  decide +kernel

theorem w519_ok12 : (loadSym w519.S4.mem 0 1144 8 == .load 0 600 8 && loadSym w519.S4.mem 0 1136 8 == .load 0 592 8
    && loadSym w519.S4.mem 0 1208 8 == .load 0 384 8 && loadSym w519.S4.mem 0 1200 8 == .load 0 376 8 && loadSym
    w519.S4.mem 0 1192 8 == .load 0 368 8 && loadSym w519.S4.mem 0 1184 8 == .load 0 360 8 && loadSym w519.S4.mem 0
    1216 8 == .load 0 392 8 && loadSym w519.S4.mem 0 1128 8 == .load 0 344 8 && loadSym w519.S4.mem 0 1120 8 ==
    .load 0 336 8 && loadSym w519.S4.mem 0 80 8 == .bin .add .W64 (.load 0 80 8) (.lit 1)) = true := by
  decide +kernel

theorem w519_ok13 : (loadSym w519.S4.mem 0 96 8 == .bin .add .W64 (.lit 16) (.load 0 96 8) && loadSym w519.S4.mem 1
    8 8 == .reg .rdx && loadSym w519.S4.mem 1 0 8 == .reg .rax && writesWithin w519.S4 [(0, 80, 88), (0, 96, 104),
    (0, 720, 912), (0, 1120, 1152), (0, 1184, 1224), (1, 0, 16)] && w519.S4.regions == [5456, 16, 16, 8] && keeps
    w519.S5 [.rbx, .r10, .r11, .r12, .r15] && w519.S5.reg .rax == some (.load 3 0 8) && w519.S5.reg .rcx == some
    (.lit 8) && w519.S5.reg .rdx == some (.lit 192) && w519.S5.reg .rsi == some (.ptr 0 720)) = true := by
  decide +kernel

theorem w519_ok14 : (w519.S5.reg .rdi == some (.ptr 0 336) && w519.S5.reg .rbp == some (.bin .add .W64 (.lit 16)
    (.reg .rbp)) && w519.S5.reg .rsp == some (.ptr 0 24) && w519.S5.reg .r8 == some (.load 0 192 8) && w519.S5.reg
    .r9 == some (.load 0 608 8) && w519.S5.reg .r13 == some (.reg .r14) && w519.S5.reg .r14 == some (.load 0 400 8)
    && loadSym w519.S5.mem 0 24 8 == .retAddr && loadSym w519.S5.mem 0 192 8 == .load 3 0 8 && loadSym w519.S5.mem 0
    864 8 == .lit 0) = true := by
  decide +kernel

theorem w519_ok15 : (loadSym w519.S5.mem 0 856 8 == .lit 8 && loadSym w519.S5.mem 0 848 8 == .lit 0 && loadSym
    w519.S5.mem 0 840 8 == .lit 0 && loadSym w519.S5.mem 0 832 8 == .lit 8 && loadSym w519.S5.mem 0 824 8 == .lit 0
    && loadSym w519.S5.mem 0 904 8 == .bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8))
    (.lit 63)) && loadSym w519.S5.mem 0 896 8 == .load 0 192 8 && loadSym w519.S5.mem 0 888 8 == .load 2 8 8 &&
    loadSym w519.S5.mem 0 880 8 == .load 2 0 8 && loadSym w519.S5.mem 0 872 8 == .lit 18446744073709551615) = true
    := by
  decide +kernel

theorem w519_ok16 : (loadSym w519.S5.mem 0 816 8 == .load 0 608 8 && loadSym w519.S5.mem 0 808 8 == .load 0 600 8 &&
    loadSym w519.S5.mem 0 800 8 == .load 0 592 8 && loadSym w519.S5.mem 0 792 8 == .load 0 408 8 && loadSym
    w519.S5.mem 0 784 8 == .load 0 400 8 && loadSym w519.S5.mem 0 776 8 == .load 0 392 8 && loadSym w519.S5.mem 0
    768 8 == .load 0 384 8 && loadSym w519.S5.mem 0 760 8 == .load 0 376 8 && loadSym w519.S5.mem 0 752 8 == .load 0
    368 8 && loadSym w519.S5.mem 0 744 8 == .load 0 360 8) = true := by
  decide +kernel

theorem w519_ok17 : (loadSym w519.S5.mem 0 736 8 == .load 0 352 8 && loadSym w519.S5.mem 0 728 8 == .load 0 344 8 &&
    loadSym w519.S5.mem 0 720 8 == .load 0 336 8 && loadSym w519.S5.mem 0 1144 8 == .load 0 600 8 && loadSym
    w519.S5.mem 0 1136 8 == .load 0 592 8 && loadSym w519.S5.mem 0 1208 8 == .load 0 384 8 && loadSym w519.S5.mem 0
    1200 8 == .load 0 376 8 && loadSym w519.S5.mem 0 1192 8 == .load 0 368 8 && loadSym w519.S5.mem 0 1184 8 ==
    .load 0 360 8 && loadSym w519.S5.mem 0 1216 8 == .load 0 392 8) = true := by
  decide +kernel

theorem w519_ok18 : (loadSym w519.S5.mem 0 1128 8 == .load 0 344 8 && loadSym w519.S5.mem 0 1120 8 == .load 0 336 8
    && loadSym w519.S5.mem 0 80 8 == .bin .add .W64 (.load 0 80 8) (.lit 1) && loadSym w519.S5.mem 0 96 8 == .bin
    .add .W64 (.lit 16) (.load 0 96 8) && loadSym w519.S5.mem 1 8 8 == .reg .rdx && loadSym w519.S5.mem 1 0 8 ==
    .reg .rax && writesWithin w519.S5 [(0, 24, 32), (0, 80, 88), (0, 96, 104), (0, 192, 200), (0, 720, 912), (0,
    1120, 1152), (0, 1184, 1224), (1, 0, 16)] && w519.S5.regions == [5456, 16, 16, 8] && keeps w519.S6 [.rbx, .r10,
    .r11] && w519.S6.reg .rax == some (.load 3 0 8)) = true := by
  decide +kernel

theorem w519_ok19 : (w519.S6.reg .rcx == some (.lit 8) && w519.S6.reg .rdx == some (.bin .shl .W64 (.lit 1) (.bin
    .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) && w519.S6.reg .rsi == some (.bin .shr .W64 (.load 0 192
    8) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) && w519.S6.reg .rdi == some (.bin .mul .W64
    (.bin .add .W64 (.load 0 352 8) (.bin .shl .W64 (.load 0 400 8) (.lit 7))) (.bin .shr .W64 (.load 0 192 8) (.bin
    .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)))) && w519.S6.reg .rbp == some (.bin .add .W64 (.lit 16)
    (.reg .rbp)) && w519.S6.reg .rsp == some (.ptr 0 32) && w519.S6.reg .r8 == some (.load 0 192 8) && w519.S6.reg
    .r9 == some (.load 0 608 8) && w519.S6.reg .r12 == some (.ptr 0 336) && w519.S6.reg .r13 == some (.reg .r14)) =
    true := by
  decide +kernel

theorem w519_ok20 : (w519.S6.reg .r14 == some (.ptr 0 872) && w519.S6.reg .r15 == some (.lit 0) && loadSym
    w519.S6.mem 0 192 8 == .load 3 0 8 && loadSym w519.S6.mem 0 864 8 == .lit 0 && loadSym w519.S6.mem 0 856 8 ==
    .lit 8 && loadSym w519.S6.mem 0 848 8 == .lit 0 && loadSym w519.S6.mem 0 840 8 == .lit 0 && loadSym w519.S6.mem
    0 832 8 == .lit 8 && loadSym w519.S6.mem 0 824 8 == .lit 0 && loadSym w519.S6.mem 0 904 8 == .bin .shl .W64
    (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) = true := by
  decide +kernel

theorem w519_ok21 : (loadSym w519.S6.mem 0 896 8 == .load 0 192 8 && loadSym w519.S6.mem 0 888 8 == .load 2 8 8 &&
    loadSym w519.S6.mem 0 880 8 == .load 2 0 8 && loadSym w519.S6.mem 0 872 8 == .lit 18446744073709551615 &&
    loadSym w519.S6.mem 0 816 8 == .load 0 608 8 && loadSym w519.S6.mem 0 808 8 == .load 0 600 8 && loadSym
    w519.S6.mem 0 800 8 == .load 0 592 8 && loadSym w519.S6.mem 0 792 8 == .load 0 408 8 && loadSym w519.S6.mem 0
    784 8 == .load 0 400 8 && loadSym w519.S6.mem 0 776 8 == .load 0 392 8) = true := by
  decide +kernel

theorem w519_ok22 : (loadSym w519.S6.mem 0 768 8 == .load 0 384 8 && loadSym w519.S6.mem 0 760 8 == .load 0 376 8 &&
    loadSym w519.S6.mem 0 752 8 == .load 0 368 8 && loadSym w519.S6.mem 0 744 8 == .load 0 360 8 && loadSym
    w519.S6.mem 0 736 8 == .load 0 352 8 && loadSym w519.S6.mem 0 728 8 == .load 0 344 8 && loadSym w519.S6.mem 0
    720 8 == .load 0 336 8 && loadSym w519.S6.mem 0 1144 8 == .load 0 600 8 && loadSym w519.S6.mem 0 1136 8 == .load
    0 592 8 && loadSym w519.S6.mem 0 1208 8 == .load 0 384 8) = true := by
  decide +kernel

theorem w519_ok23 : (loadSym w519.S6.mem 0 1200 8 == .load 0 376 8 && loadSym w519.S6.mem 0 1192 8 == .load 0 368 8
    && loadSym w519.S6.mem 0 1184 8 == .load 0 360 8 && loadSym w519.S6.mem 0 1216 8 == .load 0 392 8 && loadSym
    w519.S6.mem 0 1128 8 == .load 0 344 8 && loadSym w519.S6.mem 0 1120 8 == .load 0 336 8 && loadSym w519.S6.mem 0
    80 8 == .bin .add .W64 (.load 0 80 8) (.lit 1) && loadSym w519.S6.mem 0 96 8 == .bin .add .W64 (.lit 16) (.load
    0 96 8) && loadSym w519.S6.mem 1 8 8 == .reg .rdx && loadSym w519.S6.mem 1 0 8 == .reg .rax) = true := by
  decide +kernel

theorem w519_ok24 : (writesWithin w519.S6 [(0, 80, 88), (0, 96, 104), (0, 192, 200), (0, 720, 912), (0, 1120, 1152),
    (0, 1184, 1224), (1, 0, 16)] && w519.S6.regions == [5456, 16, 16, 8] && keeps w519.S7 [.rbx, .rcx, .rsi, .rdi,
    .r8, .r9, .r10, .r11, .r12, .r14] && w519.S7.reg .rax == some (.load 0 608 8) && w519.S7.reg .rdx == some (.lit
    0) && w519.S7.reg .rbp == some (.bin .add .W64 (.lit 16) (.reg .rbp)) && w519.S7.reg .rsp == some (.ptr 0 32) &&
    w519.S7.reg .r13 == some (.ptr 0 720) && w519.S7.reg .r15 == some (.load 0 152 8) && loadSym w519.S7.mem 0 80 8
    == .load 0 608 8) = true := by
  decide +kernel

theorem w519_ok25 : (loadSym w519.S7.mem 0 96 8 == .load 0 600 8 && loadSym w519.S7.mem 1 8 8 == .reg .rdx &&
    loadSym w519.S7.mem 1 0 8 == .reg .rax && writesWithin w519.S7 [(0, 80, 88), (0, 96, 104), (1, 0, 16)] &&
    w519.S7.regions == [5456, 16, 16, 8] && keeps w519.S8 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12,
    .r14, .r15] && w519.S8.reg .rdi == some (.load 0 72 8) && w519.S8.reg .rbp == some (.bin .add .W64 (.lit 16)
    (.reg .rbp)) && w519.S8.reg .rsp == some (.ptr 0 24) && w519.S8.reg .r13 == some (.reg .r14)) = true := by
  decide +kernel

theorem w519_ok26 : (loadSym w519.S8.mem 0 24 8 == .retAddr && loadSym w519.S8.mem 1 8 8 == .reg .rdx && loadSym
    w519.S8.mem 1 0 8 == .reg .rax && writesWithin w519.S8 [(0, 24, 32), (1, 0, 16)] && w519.S8.regions == [5456,
    16, 16, 8]) = true := by
  decide +kernel


theorem w530_ok1 : (csOk w530.S0 && keeps w530.S0 [.rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w530.S0.reg .rax ==
    some (.load 0 88 8) && w530.S0.reg .rdx == some (.bin .add .W64 (.load 0 88 8) (.lit 1)) && w530.S0.reg .rsp ==
    some (.ptr 0 32) && loadSym w530.S0.mem 0 80 8 == .bin .add .W64 (.load 0 80 8) (.lit 1) && loadSym w530.S0.mem
    0 96 8 == .bin .add .W64 (.lit 16) (.load 0 96 8) && writesWithin w530.S0 [(0, 80, 88), (0, 96, 104)] &&
    w530.S0.regions == [5456, 16, 8] && keeps w530.S1 [.rbx, .rbp, .r10, .r11, .r12, .r13, .r15]) = true := by
  decide +kernel

theorem w530_ok2 : (w530.S1.reg .rax == some (.load 0 408 8) && w530.S1.reg .rcx == some (.load 0 352 8) &&
    w530.S1.reg .rdx == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)))
    && w530.S1.reg .rsi == some (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)) && w530.S1.reg .rdi ==
    some (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8))
    (.lit 63))) (.lit 1152921504606846976)) (.lit 1)) && w530.S1.reg .rsp == some (.ptr 0 32) && w530.S1.reg .r8 ==
    some (.load 0 192 8) && w530.S1.reg .r9 == some (.load 0 608 8) && w530.S1.reg .r14 == some (.load 0 400 8) &&
    loadSym w530.S1.mem 0 1144 8 == .load 0 600 8) = true := by
  decide +kernel

theorem w530_ok3 : (loadSym w530.S1.mem 0 1136 8 == .load 0 592 8 && loadSym w530.S1.mem 0 1208 8 == .load 0 384 8
    && loadSym w530.S1.mem 0 1200 8 == .load 0 376 8 && loadSym w530.S1.mem 0 1192 8 == .load 0 368 8 && loadSym
    w530.S1.mem 0 1184 8 == .load 0 360 8 && loadSym w530.S1.mem 0 1216 8 == .load 0 392 8 && loadSym w530.S1.mem 0
    1128 8 == .load 0 344 8 && loadSym w530.S1.mem 0 1120 8 == .load 0 336 8 && loadSym w530.S1.mem 0 80 8 == .bin
    .add .W64 (.load 0 80 8) (.lit 1) && loadSym w530.S1.mem 0 96 8 == .bin .add .W64 (.lit 16) (.load 0 96 8)) =
    true := by
  decide +kernel

theorem w530_ok4 : (writesWithin w530.S1 [(0, 80, 88), (0, 96, 104), (0, 1120, 1152), (0, 1184, 1224)] &&
    w530.S1.regions == [5456, 16, 8] && keeps w530.S2 [.rbx, .rbp, .r10, .r11, .r12, .r13, .r15] && w530.S2.reg .rax
    == some (.load 0 408 8) && w530.S2.reg .rcx == some (.load 0 352 8) && w530.S2.reg .rdx == some (.bin .shl .W64
    (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) && w530.S2.reg .rsi == some (.bin .shr
    .W64 (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) && w530.S2.reg .rdi == some
    (.bin .mul .W64 (.bin .add .W64 (.load 0 352 8) (.bin .shl .W64 (.load 0 400 8) (.lit 7))) (.bin .shr .W64
    (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)))) && w530.S2.reg .rsp == some (.ptr
    0 32) && w530.S2.reg .r8 == some (.load 0 192 8)) = true := by
  decide +kernel

theorem w530_ok5 : (w530.S2.reg .r9 == some (.load 0 608 8) && w530.S2.reg .r14 == some (.load 0 400 8) && loadSym
    w530.S2.mem 0 1144 8 == .load 0 600 8 && loadSym w530.S2.mem 0 1136 8 == .load 0 592 8 && loadSym w530.S2.mem 0
    1208 8 == .load 0 384 8 && loadSym w530.S2.mem 0 1200 8 == .load 0 376 8 && loadSym w530.S2.mem 0 1192 8 ==
    .load 0 368 8 && loadSym w530.S2.mem 0 1184 8 == .load 0 360 8 && loadSym w530.S2.mem 0 1216 8 == .load 0 392 8
    && loadSym w530.S2.mem 0 1128 8 == .load 0 344 8) = true := by
  decide +kernel

theorem w530_ok6 : (loadSym w530.S2.mem 0 1120 8 == .load 0 336 8 && loadSym w530.S2.mem 0 80 8 == .bin .add .W64
    (.load 0 80 8) (.lit 1) && loadSym w530.S2.mem 0 96 8 == .bin .add .W64 (.lit 16) (.load 0 96 8) && writesWithin
    w530.S2 [(0, 80, 88), (0, 96, 104), (0, 1120, 1152), (0, 1184, 1224)] && w530.S2.regions == [5456, 16, 8] &&
    keeps w530.S3 [.rbx, .rbp, .r10, .r11, .r12, .r13, .r15] && w530.S3.reg .rax == some (.lit 0) && w530.S3.reg
    .rcx == some (.lit 8) && w530.S3.reg .rdx == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32
    (.load 0 408 8)) (.lit 63))) && w530.S3.reg .rsi == some (.bin .shr .W64 (.load 0 192 8) (.bin .and .W32 (.un
    .trunc .W32 (.load 0 408 8)) (.lit 63)))) = true := by
  decide +kernel

theorem w530_ok7 : (w530.S3.reg .rdi == some (.bin .mul .W64 (.bin .add .W64 (.load 0 352 8) (.bin .shl .W64 (.load
    0 400 8) (.lit 7))) (.bin .shr .W64 (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit
    63)))) && w530.S3.reg .rsp == some (.ptr 0 32) && w530.S3.reg .r8 == some (.load 0 192 8) && w530.S3.reg .r9 ==
    some (.load 0 608 8) && w530.S3.reg .r14 == some (.load 0 400 8) && loadSym w530.S3.mem 0 864 8 == .lit 0 &&
    loadSym w530.S3.mem 0 856 8 == .lit 8 && loadSym w530.S3.mem 0 848 8 == .lit 0 && loadSym w530.S3.mem 0 840 8 ==
    .lit 0 && loadSym w530.S3.mem 0 832 8 == .lit 8) = true := by
  decide +kernel

theorem w530_ok8 : (loadSym w530.S3.mem 0 824 8 == .lit 0 && loadSym w530.S3.mem 0 904 8 == .bin .shl .W64 (.lit 1)
    (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)) && loadSym w530.S3.mem 0 896 8 == .load 0 192 8 &&
    loadSym w530.S3.mem 0 888 8 == .load 1 8 8 && loadSym w530.S3.mem 0 880 8 == .load 1 0 8 && loadSym w530.S3.mem
    0 872 8 == .lit 18446744073709551615 && loadSym w530.S3.mem 0 816 8 == .load 0 608 8 && loadSym w530.S3.mem 0
    808 8 == .load 0 600 8 && loadSym w530.S3.mem 0 800 8 == .load 0 592 8 && loadSym w530.S3.mem 0 792 8 == .load 0
    408 8) = true := by
  decide +kernel

theorem w530_ok9 : (loadSym w530.S3.mem 0 784 8 == .load 0 400 8 && loadSym w530.S3.mem 0 776 8 == .load 0 392 8 &&
    loadSym w530.S3.mem 0 768 8 == .load 0 384 8 && loadSym w530.S3.mem 0 760 8 == .load 0 376 8 && loadSym
    w530.S3.mem 0 752 8 == .load 0 368 8 && loadSym w530.S3.mem 0 744 8 == .load 0 360 8 && loadSym w530.S3.mem 0
    736 8 == .load 0 352 8 && loadSym w530.S3.mem 0 728 8 == .load 0 344 8 && loadSym w530.S3.mem 0 720 8 == .load 0
    336 8 && loadSym w530.S3.mem 0 1144 8 == .load 0 600 8) = true := by
  decide +kernel

theorem w530_ok10 : (loadSym w530.S3.mem 0 1136 8 == .load 0 592 8 && loadSym w530.S3.mem 0 1208 8 == .load 0 384 8
    && loadSym w530.S3.mem 0 1200 8 == .load 0 376 8 && loadSym w530.S3.mem 0 1192 8 == .load 0 368 8 && loadSym
    w530.S3.mem 0 1184 8 == .load 0 360 8 && loadSym w530.S3.mem 0 1216 8 == .load 0 392 8 && loadSym w530.S3.mem 0
    1128 8 == .load 0 344 8 && loadSym w530.S3.mem 0 1120 8 == .load 0 336 8 && loadSym w530.S3.mem 0 80 8 == .bin
    .add .W64 (.load 0 80 8) (.lit 1) && loadSym w530.S3.mem 0 96 8 == .bin .add .W64 (.lit 16) (.load 0 96 8)) =
    true := by
  decide +kernel

theorem w530_ok11 : (writesWithin w530.S3 [(0, 80, 88), (0, 96, 104), (0, 720, 912), (0, 1120, 1152), (0, 1184,
    1224)] && w530.S3.regions == [5456, 16, 8] && keeps w530.S4 [.rbx, .rbp, .r10, .r11, .r12, .r13, .r15] &&
    w530.S4.reg .rax == some (.load 2 0 8) && w530.S4.reg .rcx == some (.lit 8) && w530.S4.reg .rdx == some (.lit
    192) && w530.S4.reg .rsi == some (.ptr 0 720) && w530.S4.reg .rdi == some (.ptr 0 336) && w530.S4.reg .rsp ==
    some (.ptr 0 24) && w530.S4.reg .r8 == some (.load 0 192 8)) = true := by
  decide +kernel

theorem w530_ok12 : (w530.S4.reg .r9 == some (.load 0 608 8) && w530.S4.reg .r14 == some (.load 0 400 8) && loadSym
    w530.S4.mem 0 24 8 == .retAddr && loadSym w530.S4.mem 0 192 8 == .load 2 0 8 && loadSym w530.S4.mem 0 864 8 ==
    .lit 0 && loadSym w530.S4.mem 0 856 8 == .lit 8 && loadSym w530.S4.mem 0 848 8 == .lit 0 && loadSym w530.S4.mem
    0 840 8 == .lit 0 && loadSym w530.S4.mem 0 832 8 == .lit 8 && loadSym w530.S4.mem 0 824 8 == .lit 0) = true :=
    by
  decide +kernel

theorem w530_ok13 : (loadSym w530.S4.mem 0 904 8 == .bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load
    0 408 8)) (.lit 63)) && loadSym w530.S4.mem 0 896 8 == .load 0 192 8 && loadSym w530.S4.mem 0 888 8 == .load 1 8
    8 && loadSym w530.S4.mem 0 880 8 == .load 1 0 8 && loadSym w530.S4.mem 0 872 8 == .lit 18446744073709551615 &&
    loadSym w530.S4.mem 0 816 8 == .load 0 608 8 && loadSym w530.S4.mem 0 808 8 == .load 0 600 8 && loadSym
    w530.S4.mem 0 800 8 == .load 0 592 8 && loadSym w530.S4.mem 0 792 8 == .load 0 408 8 && loadSym w530.S4.mem 0
    784 8 == .load 0 400 8) = true := by
  decide +kernel

theorem w530_ok14 : (loadSym w530.S4.mem 0 776 8 == .load 0 392 8 && loadSym w530.S4.mem 0 768 8 == .load 0 384 8 &&
    loadSym w530.S4.mem 0 760 8 == .load 0 376 8 && loadSym w530.S4.mem 0 752 8 == .load 0 368 8 && loadSym
    w530.S4.mem 0 744 8 == .load 0 360 8 && loadSym w530.S4.mem 0 736 8 == .load 0 352 8 && loadSym w530.S4.mem 0
    728 8 == .load 0 344 8 && loadSym w530.S4.mem 0 720 8 == .load 0 336 8 && loadSym w530.S4.mem 0 1144 8 == .load
    0 600 8 && loadSym w530.S4.mem 0 1136 8 == .load 0 592 8) = true := by
  decide +kernel

theorem w530_ok15 : (loadSym w530.S4.mem 0 1208 8 == .load 0 384 8 && loadSym w530.S4.mem 0 1200 8 == .load 0 376 8
    && loadSym w530.S4.mem 0 1192 8 == .load 0 368 8 && loadSym w530.S4.mem 0 1184 8 == .load 0 360 8 && loadSym
    w530.S4.mem 0 1216 8 == .load 0 392 8 && loadSym w530.S4.mem 0 1128 8 == .load 0 344 8 && loadSym w530.S4.mem 0
    1120 8 == .load 0 336 8 && loadSym w530.S4.mem 0 80 8 == .bin .add .W64 (.load 0 80 8) (.lit 1) && loadSym
    w530.S4.mem 0 96 8 == .bin .add .W64 (.lit 16) (.load 0 96 8) && writesWithin w530.S4 [(0, 24, 32), (0, 80, 88),
    (0, 96, 104), (0, 192, 200), (0, 720, 912), (0, 1120, 1152), (0, 1184, 1224)]) = true := by
  decide +kernel

theorem w530_ok16 : (w530.S4.regions == [5456, 16, 8] && keeps w530.S5 [.rbx, .rbp, .r10, .r11, .r13] && w530.S5.reg
    .rax == some (.load 2 0 8) && w530.S5.reg .rcx == some (.lit 8) && w530.S5.reg .rdx == some (.bin .shl .W64
    (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) && w530.S5.reg .rsi == some (.bin .shr
    .W64 (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) && w530.S5.reg .rdi == some
    (.bin .mul .W64 (.bin .add .W64 (.load 0 352 8) (.bin .shl .W64 (.load 0 400 8) (.lit 7))) (.bin .shr .W64
    (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)))) && w530.S5.reg .rsp == some (.ptr
    0 32) && w530.S5.reg .r8 == some (.load 0 192 8) && w530.S5.reg .r9 == some (.load 0 608 8)) = true := by
  decide +kernel

theorem w530_ok17 : (w530.S5.reg .r12 == some (.ptr 0 336) && w530.S5.reg .r14 == some (.ptr 0 872) && w530.S5.reg
    .r15 == some (.lit 0) && loadSym w530.S5.mem 0 192 8 == .load 2 0 8 && loadSym w530.S5.mem 0 864 8 == .lit 0 &&
    loadSym w530.S5.mem 0 856 8 == .lit 8 && loadSym w530.S5.mem 0 848 8 == .lit 0 && loadSym w530.S5.mem 0 840 8 ==
    .lit 0 && loadSym w530.S5.mem 0 832 8 == .lit 8 && loadSym w530.S5.mem 0 824 8 == .lit 0) = true := by
  decide +kernel

theorem w530_ok18 : (loadSym w530.S5.mem 0 904 8 == .bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load
    0 408 8)) (.lit 63)) && loadSym w530.S5.mem 0 896 8 == .load 0 192 8 && loadSym w530.S5.mem 0 888 8 == .load 1 8
    8 && loadSym w530.S5.mem 0 880 8 == .load 1 0 8 && loadSym w530.S5.mem 0 872 8 == .lit 18446744073709551615 &&
    loadSym w530.S5.mem 0 816 8 == .load 0 608 8 && loadSym w530.S5.mem 0 808 8 == .load 0 600 8 && loadSym
    w530.S5.mem 0 800 8 == .load 0 592 8 && loadSym w530.S5.mem 0 792 8 == .load 0 408 8 && loadSym w530.S5.mem 0
    784 8 == .load 0 400 8) = true := by
  decide +kernel

theorem w530_ok19 : (loadSym w530.S5.mem 0 776 8 == .load 0 392 8 && loadSym w530.S5.mem 0 768 8 == .load 0 384 8 &&
    loadSym w530.S5.mem 0 760 8 == .load 0 376 8 && loadSym w530.S5.mem 0 752 8 == .load 0 368 8 && loadSym
    w530.S5.mem 0 744 8 == .load 0 360 8 && loadSym w530.S5.mem 0 736 8 == .load 0 352 8 && loadSym w530.S5.mem 0
    728 8 == .load 0 344 8 && loadSym w530.S5.mem 0 720 8 == .load 0 336 8 && loadSym w530.S5.mem 0 1144 8 == .load
    0 600 8 && loadSym w530.S5.mem 0 1136 8 == .load 0 592 8) = true := by
  decide +kernel

theorem w530_ok20 : (loadSym w530.S5.mem 0 1208 8 == .load 0 384 8 && loadSym w530.S5.mem 0 1200 8 == .load 0 376 8
    && loadSym w530.S5.mem 0 1192 8 == .load 0 368 8 && loadSym w530.S5.mem 0 1184 8 == .load 0 360 8 && loadSym
    w530.S5.mem 0 1216 8 == .load 0 392 8 && loadSym w530.S5.mem 0 1128 8 == .load 0 344 8 && loadSym w530.S5.mem 0
    1120 8 == .load 0 336 8 && loadSym w530.S5.mem 0 80 8 == .bin .add .W64 (.load 0 80 8) (.lit 1) && loadSym
    w530.S5.mem 0 96 8 == .bin .add .W64 (.lit 16) (.load 0 96 8) && writesWithin w530.S5 [(0, 80, 88), (0, 96,
    104), (0, 192, 200), (0, 720, 912), (0, 1120, 1152), (0, 1184, 1224)]) = true := by
  decide +kernel

theorem w530_ok21 : (w530.S5.regions == [5456, 16, 8] && keeps w530.S6 [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9,
    .r10, .r11, .r12, .r14] && w530.S6.reg .rax == some (.load 0 608 8) && w530.S6.reg .rdx == some (.lit 0) &&
    w530.S6.reg .rsp == some (.ptr 0 32) && w530.S6.reg .r13 == some (.ptr 0 720) && w530.S6.reg .r15 == some (.load
    0 152 8) && loadSym w530.S6.mem 0 80 8 == .load 0 608 8 && loadSym w530.S6.mem 0 96 8 == .load 0 600 8 &&
    writesWithin w530.S6 [(0, 80, 88), (0, 96, 104)]) = true := by
  decide +kernel

theorem w530_ok22 : (w530.S6.regions == [5456, 16, 8]) = true := by
  decide +kernel


theorem w547_ok1 : (keeps w547.S0 [.rbx, .rbp, .r10, .r11, .r12, .r14, .r15] && w547.S0.reg .rax == some (.load 0
    176 8) && w547.S0.reg .rcx == some (.reg .r15) && w547.S0.reg .rdx == some (.load 2 16 8) && w547.S0.reg .rsi ==
    some (.load 2 8 8) && w547.S0.reg .rdi == some (.ptr 0 720) && w547.S0.reg .rsp == some (.ptr 0 24) &&
    w547.S0.reg .r8 == some (.load 0 656 8) && w547.S0.reg .r9 == some (.load 0 120 8) && w547.S0.reg .r13 == some
    (.ptr 0 720)) = true := by
  decide +kernel

theorem w547_ok2 : (loadSym w547.S0.mem 0 24 8 == .retAddr && loadSym w547.S0.mem 0 216 8 == .bin .add .W64 (.reg
    .rdx) (.bin .mul .W64 (.reg .rdx) (.lit 2)) && loadSym w547.S0.mem 0 104 8 == .bin .add .W64 (.load 0 200 8)
    (.bin .shl .W64 (.reg .rdx) (.lit 7)) && loadSym w547.S0.mem 0 160 8 == .reg .rdx && loadSym w547.S0.mem 0 56 8
    == .load 1 8 8 && loadSym w547.S0.mem 0 40 8 == .load 1 0 8 && writesWithin w547.S0 [(0, 24, 32), (0, 40, 48),
    (0, 56, 64), (0, 104, 112), (0, 160, 168), (0, 216, 224)] && w547.S0.regions == [5456, 16, 24]) = true := by
  decide +kernel


end

end X86.Pilot.StackOpenWalksW2
