module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym

/-!
# `stack_open::open`: the walks from directives 570 to 693

From `scripts/walkgen.py Stack_open_open` (its draft's walks starting in this range, the cuts of the whole function).
Region 0 is the stack, 5456 bytes up to the return address's end (the body's RSP, `B m`, at 32), each walk's decided
check (`wI_ok`) its leaves' registers, writes and regions.
-/

namespace X86.Pilot.StackOpenWalksW3

open X86.Sym X86.Code.F.Stack_open_open

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w570` from directive 570, `movq 688(%rsp), %rax`; regions 1 at `.bin .add .W64 (.load 0 176 8) (.bin
.mul .W64 (.load 0 216 8) (.lit 8))`. -/
def S570 : SState := ((init [5456, 24] [(.r13, .ptr 0 720), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.load 0 176 8) (.bin .mul .W64 (.load 0 216 8) (.lit 8))) 1 0
/-- Walk `w582` from directive 582, `.LStack_open_open_89:`; regions 1 at `.reg .rax`, 2 at `.bin .add .W64 (.load
0 176 8) (.bin .mul .W64 (.load 0 216 8) (.lit 8))`. -/
def S582 : SState := (((init [5456, 16, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rax) 1 0).withAlias
    (.bin .add .W64 (.load 0 176 8) (.bin .mul .W64 (.load 0 216 8) (.lit 8))) 2 0
/-- Walk `w601` from directive 601, `.LStack_open_open_93:`. -/
def S601 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w614` from directive 614, `movq %rax, %rcx`. -/
def S614 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w621` from directive 621, `.LStack_open_open_95:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin .shl
.W32 (.ite (.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0))) (.un .trunc .W32 (.un
.tzcnt .W64 (.reg .rax))) (.bin .add .W32 (.lit 64) (.un .tzcnt .W64 (.reg .rdx)))) (.lit 4))`. -/
def S621 : SState := ((init [5456, 3336] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.ptr 0 32)
    (.bin .shl .W32 (.ite (.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0))) (.un .trunc .W32
    (.un .tzcnt .W64 (.reg .rax))) (.bin .add .W32 (.lit 64) (.un .tzcnt .W64 (.reg .rdx)))) (.lit 4))) 1 0
/-- Walk `w648` from directive 648, `movq %rax, (%r12,%r15)`; regions 1 at `.bin .add .W64 (.reg .r12) (.reg
.r15)`, 2 at `.bin .add .W64 (.load 0 176 8) (.bin .mul .W64 (.load 0 216 8) (.lit 8))`. -/
def S648 : SState := (((init [5456, 16, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .r12)
    (.reg .r15)) 1 0).withAlias (.bin .add .W64 (.load 0 176 8) (.bin .mul .W64 (.load 0 216 8) (.lit 8))) 2 0
/-- Walk `w664` from directive 664, `.LStack_open_open_100:`; regions 1 at `.bin .add .W64 (.load 0 176 8) (.bin
.mul .W64 (.load 0 216 8) (.lit 8))`. -/
def S664 : SState := ((init [5456, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.load 0 176 8)
    (.bin .mul .W64 (.load 0 216 8) (.lit 8))) 1 0
/-- Walk `w676` from directive 676, `movq 200(%rsp), %rbx`. -/
def S676 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w682` from directive 682, `movq 624(%rsp), %r9`; regions 1 at `.reg .r14`. -/
def S682 : SState := ((init [5456, 24] [(.r13, .ptr 0 720), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r14) 1
    0
/-- Walk `w689` from directive 689, `movq 8(%r14), %rsi`; regions 1 at `.reg .r14`. -/
def S689 : SState := ((init [5456, 24] [(.r13, .ptr 0 720), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r14) 1
    0
/-- Walk `w693` from directive 693, `movb 624(%rsp), %r15b`; regions 1 at `.bin .add .W64 (.load 0 392 8) (.bin
.mul .W64 (.load 0 400 8) (.lit 88))`, 2 at `.load 0 184 8`, 3 at `.load 0 312 8`. -/
def S693 : SState := ((((init [5456, 88, 16, 8] [(.r13, .ptr 0 720), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias
    (.bin .add .W64 (.load 0 392 8) (.bin .mul .W64 (.load 0 400 8) (.lit 88))) 1 0).withAlias (.load 0 184 8) 2
    0).withAlias (.load 0 312 8) 3 0

sym_walk w570 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 570 S570
sym_walk w582 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 582 S582
sym_walk w601 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 601 S601
sym_walk w614 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 614 S614
sym_walk w621 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 621 S621
sym_walk w648 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 648 S648
sym_walk w664 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 664 S664
sym_walk w676 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 676 S676
sym_walk w682 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 682 S682
sym_walk w689 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 689 S689
sym_walk w693 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 693 S693

theorem w570_ok1 : (keeps w570.S0 [.rbx, .rbp, .r10, .r11, .r12] && w570.S0.reg .rax == some (.load 0 176 8) &&
    w570.S0.reg .rcx == some (.load 0 152 8) && w570.S0.reg .rdx == some (.load 1 16 8) && w570.S0.reg .rsi == some
    (.load 1 8 8) && w570.S0.reg .rdi == some (.ptr 0 224) && w570.S0.reg .rsp == some (.ptr 0 24) && w570.S0.reg
    .r8 == some (.lit 0) && w570.S0.reg .r9 == some (.lit 6) && w570.S0.reg .r13 == some (.ptr 0 720)) = true := by
  decide +kernel

theorem w570_ok2 : (w570.S0.reg .r14 == some (.bin .add .W64 (.load 0 176 8) (.bin .mul .W64 (.load 0 216 8) (.lit
    8))) && w570.S0.reg .r15 == some (.load 0 152 8) && loadSym w570.S0.mem 0 24 8 == .retAddr && loadSym
    w570.S0.mem 0 128 8 == .load 0 728 8 && loadSym w570.S0.mem 0 208 8 == .load 0 720 8 && writesWithin w570.S0
    [(0, 24, 32), (0, 128, 136), (0, 208, 216)] && w570.S0.regions == [5456, 24] && keeps w570.S1 [.rbx, .rdx, .rsi,
    .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w570.S1.reg .rax == some (.load 0 728 8) && w570.S1.reg .rcx ==
    some (.load 0 736 8)) = true := by
  decide +kernel

theorem w570_ok3 : (w570.S1.reg .rdi == some (.load 0 728 8) && w570.S1.reg .rsp == some (.ptr 0 24) && w570.S1.reg
    .r13 == some (.ptr 0 720) && loadSym w570.S1.mem 0 24 8 == .retAddr && loadSym w570.S1.mem 0 128 8 == .load 0
    728 8 && loadSym w570.S1.mem 0 208 8 == .load 0 720 8 && writesWithin w570.S1 [(0, 24, 32), (0, 128, 136), (0,
    208, 216)] && w570.S1.regions == [5456, 24] && keeps w570.S2 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10,
    .r11, .r12, .r14, .r15] && w570.S2.reg .rax == some (.load 0 728 8)) = true := by
  decide +kernel

theorem w570_ok4 : (w570.S2.reg .rcx == some (.bin .add .W64 (.load 0 728 8) (.bin .shl .W64 (.load 0 736 8) (.lit
    4))) && w570.S2.reg .rsp == some (.ptr 0 32) && w570.S2.reg .r13 == some (.ptr 0 720) && loadSym w570.S2.mem 0
    72 8 == .lit 0 && loadSym w570.S2.mem 0 88 8 == .bin .add .W64 (.load 0 728 8) (.bin .shl .W64 (.load 0 736 8)
    (.lit 4)) && loadSym w570.S2.mem 0 128 8 == .load 0 728 8 && loadSym w570.S2.mem 0 208 8 == .load 0 720 8 &&
    writesWithin w570.S2 [(0, 72, 80), (0, 88, 96), (0, 128, 136), (0, 208, 216)] && w570.S2.regions == [5456, 24])
    = true := by
  decide +kernel


theorem w582_ok1 : (keeps w582.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w582.S0.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) && w582.S0.reg .rbx == some (.load 1 0 8) &&
    w582.S0.reg .rbp == some (.load 1 8 8) && w582.S0.reg .rsp == some (.ptr 0 32) && loadSym w582.S0.mem 0 72 8 ==
    .bin .add .W64 (.load 0 72 8) (.lit 1) && loadSym w582.S0.mem 0 48 8 == .reg .rax && writesWithin w582.S0 [(0,
    48, 56), (0, 72, 80)] && w582.S0.regions == [5456, 16, 24] && keeps w582.S1 [.r10, .r11, .r12, .r13]) = true :=
    by
  decide +kernel

theorem w582_ok2 : (w582.S1.reg .rax == some (.load 0 176 8) && w582.S1.reg .rbx == some (.load 1 0 8) &&
    w582.S1.reg .rcx == some (.load 0 152 8) && w582.S1.reg .rdx == some (.load 2 16 8) && w582.S1.reg .rsi == some
    (.load 2 8 8) && w582.S1.reg .rdi == some (.ptr 0 224) && w582.S1.reg .rbp == some (.load 1 8 8) && w582.S1.reg
    .rsp == some (.ptr 0 24) && w582.S1.reg .r8 == some (.lit 0) && w582.S1.reg .r9 == some (.lit 6)) = true := by
  decide +kernel

theorem w582_ok3 : (w582.S1.reg .r14 == some (.bin .add .W64 (.load 0 176 8) (.bin .mul .W64 (.load 0 216 8) (.lit
    8))) && w582.S1.reg .r15 == some (.load 0 152 8) && loadSym w582.S1.mem 0 24 8 == .retAddr && loadSym
    w582.S1.mem 0 72 8 == .bin .add .W64 (.load 0 72 8) (.lit 1) && loadSym w582.S1.mem 0 48 8 == .reg .rax &&
    writesWithin w582.S1 [(0, 24, 32), (0, 48, 56), (0, 72, 80)] && w582.S1.regions == [5456, 16, 24] && keeps
    w582.S2 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w582.S2.reg .rax == some (.bin .add
    .W64 (.lit 16) (.reg .rax)) && w582.S2.reg .rbx == some (.load 1 0 8)) = true := by
  decide +kernel

theorem w582_ok4 : (w582.S2.reg .rdi == some (.load 0 128 8) && w582.S2.reg .rbp == some (.load 1 8 8) &&
    w582.S2.reg .rsp == some (.ptr 0 24) && loadSym w582.S2.mem 0 24 8 == .retAddr && loadSym w582.S2.mem 0 72 8 ==
    .bin .add .W64 (.load 0 72 8) (.lit 1) && loadSym w582.S2.mem 0 48 8 == .reg .rax && writesWithin w582.S2 [(0,
    24, 32), (0, 48, 56), (0, 72, 80)] && w582.S2.regions == [5456, 16, 24] && keeps w582.S3 [.rcx, .rdx, .rsi,
    .rdi, .r8, .r9, .r10, .r11, .r13, .r14, .r15] && w582.S3.reg .rax == some (.bin .sub .W64 (.load 0 80 8) (.bin
    .add .W64 (.load 0 104 8) (.bin .mul .W64 (.load 0 72 8) (.load 0 112 8))))) = true := by
  decide +kernel

theorem w582_ok5 : (w582.S3.reg .rbx == some (.load 1 0 8) && w582.S3.reg .rbp == some (.load 1 8 8) && w582.S3.reg
    .rsp == some (.ptr 0 32) && w582.S3.reg .r12 == some (.bin .add .W64 (.load 0 104 8) (.bin .mul .W64 (.load 0 72
    8) (.load 0 112 8))) && loadSym w582.S3.mem 0 48 8 == .reg .rax && writesWithin w582.S3 [(0, 48, 56)] &&
    w582.S3.regions == [5456, 16, 24] && keeps w582.S4 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14,
    .r15] && w582.S4.reg .rax == some (.bin .sub .W64 (.load 0 80 8) (.bin .add .W64 (.load 0 104 8) (.bin .mul .W64
    (.load 0 72 8) (.load 0 112 8)))) && w582.S4.reg .rbx == some (.load 1 0 8)) = true := by
  decide +kernel

theorem w582_ok6 : (w582.S4.reg .rbp == some (.load 1 8 8) && w582.S4.reg .rsp == some (.ptr 0 32) && w582.S4.reg
    .r12 == some (.bin .add .W64 (.load 0 104 8) (.bin .mul .W64 (.load 0 72 8) (.load 0 112 8))) && loadSym
    w582.S4.mem 0 48 8 == .reg .rax && writesWithin w582.S4 [(0, 48, 56)] && w582.S4.regions == [5456, 16, 24] &&
    keeps w582.S5 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r14] && w582.S5.reg .rax == some (.bin .sub .W64
    (.load 0 80 8) (.bin .add .W64 (.load 0 104 8) (.bin .mul .W64 (.load 0 72 8) (.load 0 112 8)))) && w582.S5.reg
    .rbx == some (.load 1 0 8) && w582.S5.reg .rbp == some (.load 1 8 8)) = true := by
  decide +kernel

theorem w582_ok7 : (w582.S5.reg .rsp == some (.ptr 0 32) && w582.S5.reg .r12 == some (.bin .add .W64 (.load 0 96 8)
    (.bin .shl .W64 (.bin .add .W64 (.load 0 104 8) (.bin .mul .W64 (.load 0 72 8) (.load 0 112 8))) (.lit 4))) &&
    w582.S5.reg .r13 == some (.lit 0) && w582.S5.reg .r15 == some (.lit 0) && loadSym w582.S5.mem 0 48 8 == .reg
    .rax && writesWithin w582.S5 [(0, 48, 56)] && w582.S5.regions == [5456, 16, 24]) = true := by
  decide +kernel


theorem w601_ok1 : (csOk w601.S0 && keeps w601.S0 [.r8, .r9, .r10, .r11] && w601.S0.reg .rax == some (.lit 0) &&
    w601.S0.reg .rcx == some (.reg .rbp) && w601.S0.reg .rdx == some (.reg .rbx) && w601.S0.reg .rsi == some (.ite
    (.not (.cmp .eq .W8 (.bin .and .W8 (.reg .r13) (.lit 64)) (.lit 0))) (.bin .shl .W64 (.lit 1) (.reg .r13))
    (.tern .shld .W64 (.lit 0) (.lit 1) (.un .trunc .W32 (.reg .r13)))) && w601.S0.reg .rdi == some (.ite (.not
    (.cmp .eq .W8 (.bin .and .W8 (.reg .r13) (.lit 64)) (.lit 0))) (.lit 0) (.bin .shl .W64 (.lit 1) (.reg .r13)))
    && w601.S0.reg .rsp == some (.ptr 0 24) && loadSym w601.S0.mem 0 24 8 == .retAddr && writesWithin w601.S0 [(0,
    24, 32)]) = true := by
  decide +kernel

theorem w601_ok2 : (w601.S0.regions == [5456]) = true := by
  decide +kernel


theorem w614_ok1 : (keeps w614.S0 [.rax, .rbx, .rbp, .r9, .r10, .r11, .r12, .r15] && w614.S0.reg .rcx == some (.lit
    0) && w614.S0.reg .rdx == some (.lit 0) && w614.S0.reg .rsi == some (.load 0 56 8) && w614.S0.reg .rdi == some
    (.load 0 40 8) && w614.S0.reg .rsp == some (.ptr 0 24) && w614.S0.reg .r8 == some (.lit 0) && w614.S0.reg .r13
    == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w614.S0.reg .r14 == some (.bin .add .W64 (.reg .r15) (.lit 16))
    && loadSym w614.S0.mem 0 24 8 == .retAddr) = true := by
  decide +kernel

theorem w614_ok2 : (writesWithin w614.S0 [(0, 24, 32)] && w614.S0.regions == [5456] && csOk w614.S1 && keeps w614.S1
    [.rax, .rdx, .rsi, .rdi, .r9, .r10, .r11] && w614.S1.reg .rcx == some (.lit 0) && w614.S1.reg .rsp == some (.ptr
    0 32) && w614.S1.reg .r8 == some (.lit 0) && w614.S1.mem == [] && w614.S1.regions == [5456]) = true := by
  decide +kernel


theorem w621_ok1 : (csOk w621.S0 && keeps w621.S0 [.r9, .r10, .r11] && w621.S0.reg .rax == some (.bin .and .W64
    (.reg .rax) (.bin .add .W64 (.lit 18446744073709551615) (.reg .rax))) && w621.S0.reg .rcx == some (.bin .xor
    .W64 (.reg .rcx) (.load 1 3328 8)) && w621.S0.reg .rdx == some (.bin .and .W64 (.reg .rdx) (.bin .add .W64 (.bin
    .add .W64 (.lit 18446744073709551615) (.reg .rdx)) (.ite (.cmp .addC .W64 (.lit 18446744073709551615) (.reg
    .rax)) (.lit 1) (.lit 0)))) && w621.S0.reg .rdi == some (.bin .add .W64 (.bin .add .W64 (.lit
    18446744073709551615) (.reg .rdx)) (.ite (.cmp .addC .W64 (.lit 18446744073709551615) (.reg .rax)) (.lit 1)
    (.lit 0))) && w621.S0.reg .rsp == some (.ptr 0 32) && w621.S0.reg .r8 == some (.bin .xor .W64 (.reg .r8) (.load
    1 3320 8)) && w621.S0.mem == [] && w621.S0.regions == [5456, 3336]) = true := by
  decide +kernel

theorem w621_ok2 : (keeps w621.S1 [.rbx, .rbp, .r9, .r10, .r11, .r12, .r15] && w621.S1.reg .rax == some (.bin .and
    .W64 (.reg .rax) (.bin .add .W64 (.lit 18446744073709551615) (.reg .rax))) && w621.S1.reg .rcx == some (.bin
    .xor .W64 (.reg .rcx) (.load 1 3328 8)) && w621.S1.reg .rdx == some (.bin .xor .W64 (.reg .r8) (.load 1 3320 8))
    && w621.S1.reg .rsi == some (.load 0 56 8) && w621.S1.reg .rdi == some (.load 0 40 8) && w621.S1.reg .rsp ==
    some (.ptr 0 24) && w621.S1.reg .r8 == some (.bin .xor .W64 (.reg .r8) (.load 1 3320 8)) && w621.S1.reg .r13 ==
    some (.bin .add .W64 (.reg .r13) (.lit 1)) && w621.S1.reg .r14 == some (.bin .add .W64 (.reg .r15) (.lit 16))) =
    true := by
  decide +kernel

theorem w621_ok3 : (loadSym w621.S1.mem 0 24 8 == .retAddr && writesWithin w621.S1 [(0, 24, 32)] && w621.S1.regions
    == [5456, 3336]) = true := by
  decide +kernel


theorem w648_ok1 : (keeps w648.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14]
    && w648.S0.reg .rsp == some (.ptr 0 32) && w648.S0.reg .r15 == some (.reg .r14) && loadSym w648.S0.mem 1 8 8 ==
    .reg .rdx && loadSym w648.S0.mem 1 0 8 == .reg .rax && writesWithin w648.S0 [(1, 0, 16)] && w648.S0.regions ==
    [5456, 16, 24] && keeps w648.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w648.S1.reg .rax == some (.bin .add .W64 (.lit 16) (.load 0 48 8)) && w648.S1.reg .rsp == some (.ptr 0 32)) =
    true := by
  decide +kernel

theorem w648_ok2 : (w648.S1.reg .r15 == some (.reg .r14) && loadSym w648.S1.mem 0 72 8 == .bin .add .W64 (.load 0 72
    8) (.lit 1) && loadSym w648.S1.mem 1 8 8 == .reg .rdx && loadSym w648.S1.mem 1 0 8 == .reg .rax && writesWithin
    w648.S1 [(0, 72, 80), (1, 0, 16)] && w648.S1.regions == [5456, 16, 24] && keeps w648.S2 [.rbx, .rbp, .r10, .r11,
    .r12, .r13] && w648.S2.reg .rax == some (.load 0 176 8) && w648.S2.reg .rcx == some (.load 0 152 8) &&
    w648.S2.reg .rdx == some (.load 2 16 8)) = true := by
  decide +kernel

theorem w648_ok3 : (w648.S2.reg .rsi == some (.load 2 8 8) && w648.S2.reg .rdi == some (.ptr 0 224) && w648.S2.reg
    .rsp == some (.ptr 0 24) && w648.S2.reg .r8 == some (.lit 0) && w648.S2.reg .r9 == some (.lit 6) && w648.S2.reg
    .r14 == some (.bin .add .W64 (.load 0 176 8) (.bin .mul .W64 (.load 0 216 8) (.lit 8))) && w648.S2.reg .r15 ==
    some (.load 0 152 8) && loadSym w648.S2.mem 0 24 8 == .retAddr && loadSym w648.S2.mem 0 72 8 == .bin .add .W64
    (.load 0 72 8) (.lit 1) && loadSym w648.S2.mem 1 8 8 == .reg .rdx) = true := by
  decide +kernel

theorem w648_ok4 : (loadSym w648.S2.mem 1 0 8 == .reg .rax && writesWithin w648.S2 [(0, 24, 32), (0, 72, 80), (1, 0,
    16)] && w648.S2.regions == [5456, 16, 24] && keeps w648.S3 [.rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11,
    .r12, .r13, .r14] && w648.S3.reg .rax == some (.bin .add .W64 (.lit 16) (.load 0 48 8)) && w648.S3.reg .rdi ==
    some (.load 0 128 8) && w648.S3.reg .rsp == some (.ptr 0 24) && w648.S3.reg .r15 == some (.reg .r14) && loadSym
    w648.S3.mem 0 24 8 == .retAddr && loadSym w648.S3.mem 0 72 8 == .bin .add .W64 (.load 0 72 8) (.lit 1)) = true
    := by
  decide +kernel

theorem w648_ok5 : (loadSym w648.S3.mem 1 8 8 == .reg .rdx && loadSym w648.S3.mem 1 0 8 == .reg .rax && writesWithin
    w648.S3 [(0, 24, 32), (0, 72, 80), (1, 0, 16)] && w648.S3.regions == [5456, 16, 24]) = true := by
  decide +kernel


theorem w664_ok1 : (keeps w664.S0 [.rbx, .rbp, .r10, .r11, .r12, .r13] && w664.S0.reg .rax == some (.load 0 176 8)
    && w664.S0.reg .rcx == some (.load 0 152 8) && w664.S0.reg .rdx == some (.load 1 16 8) && w664.S0.reg .rsi ==
    some (.load 1 8 8) && w664.S0.reg .rdi == some (.ptr 0 224) && w664.S0.reg .rsp == some (.ptr 0 24) &&
    w664.S0.reg .r8 == some (.lit 0) && w664.S0.reg .r9 == some (.lit 6) && w664.S0.reg .r14 == some (.bin .add .W64
    (.load 0 176 8) (.bin .mul .W64 (.load 0 216 8) (.lit 8)))) = true := by
  decide +kernel

theorem w664_ok2 : (w664.S0.reg .r15 == some (.load 0 152 8) && loadSym w664.S0.mem 0 24 8 == .retAddr &&
    writesWithin w664.S0 [(0, 24, 32)] && w664.S0.regions == [5456, 24]) = true := by
  decide +kernel


theorem w676_ok : (keeps w676.S0 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w676.S0.reg .rbx == some (.load 0 232 8) && w676.S0.reg .rdx == some (.load 0 240 8) &&
    w676.S0.reg .rsi == some (.load 0 232 8) && w676.S0.reg .rdi == some (.ptr 0 720) &&
    w676.S0.reg .rsp == some (.ptr 0 24) && w676.S0.reg .r13 == some (.ptr 0 720) &&
    loadSym w676.S0.mem 0 24 8 == .retAddr && writesWithin w676.S0 [(0, 24, 32)] &&
    w676.S0.regions == [5456]) = true := by
  decide +kernel

theorem w682_ok1 : (keeps w682.S0 [.rax, .rbx, .rbp, .r10, .r11, .r12, .r14, .r15] && w682.S0.reg .rcx == some (.reg
    .r15) && w682.S0.reg .rdx == some (.load 1 16 8) && w682.S0.reg .rsi == some (.load 1 8 8) && w682.S0.reg .rdi
    == some (.ptr 0 744) && w682.S0.reg .rsp == some (.ptr 0 24) && w682.S0.reg .r8 == some (.lit 6) && w682.S0.reg
    .r9 == some (.load 0 656 8) && w682.S0.reg .r13 == some (.ptr 0 720) && loadSym w682.S0.mem 0 24 8 == .retAddr)
    = true := by
  decide +kernel

theorem w682_ok2 : (writesWithin w682.S0 [(0, 24, 32)] && w682.S0.regions == [5456, 24]) = true := by
  decide +kernel


theorem w689_ok : (keeps w689.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w689.S0.reg .rdx == some (.load 1 16 8) && w689.S0.reg .rsi == some (.load 1 8 8) &&
    w689.S0.reg .rdi == some (.ptr 0 768) && w689.S0.reg .rsp == some (.ptr 0 24) &&
    w689.S0.reg .r13 == some (.ptr 0 720) && loadSym w689.S0.mem 0 24 8 == .retAddr &&
    writesWithin w689.S0 [(0, 24, 32)] && w689.S0.regions == [5456, 24]) = true := by
  decide +kernel

theorem w693_ok1 : (keeps w693.S0 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11] && w693.S0.reg .rax == some (.load 0 104
    8) && w693.S0.reg .rcx == some (.load 0 392 8) && w693.S0.reg .rdx == some (.bin .add .W64 (.load 0 160 8) (.lit
    1)) && w693.S0.reg .rsi == some (.load 0 784 8) && w693.S0.reg .rsp == some (.ptr 0 32) && w693.S0.reg .r12 ==
    some (.load 0 144 8) && w693.S0.reg .r13 == some (.ptr 0 720) && w693.S0.reg .r14 == some (.bin .add .W64 (.load
    0 400 8) (.lit 1)) && w693.S0.reg .r15 == some (.load 0 152 8)) = true := by
  decide +kernel

theorem w693_ok2 : (loadSym w693.S0.mem 0 400 8 == .bin .add .W64 (.load 0 400 8) (.lit 1) && loadSym w693.S0.mem 1
    80 8 == .load 0 104 8 && loadSym w693.S0.mem 1 72 8 == .bin .bzhi .W64 (.load 0 152 8) (.bin .and .W32 (.bin
    .merge .W8 (.reg .r15) (.un .trunc .W8 (.load 0 656 1))) (.lit 63)) && loadSym w693.S0.mem 1 24 8 == .load 0 744
    8 && loadSym w693.S0.mem 1 16 8 == .load 0 736 8 && loadSym w693.S0.mem 1 8 8 == .load 0 728 8 && loadSym
    w693.S0.mem 1 0 8 == .load 0 720 8 && loadSym w693.S0.mem 1 56 8 == .load 0 776 8 && loadSym w693.S0.mem 1 48 8
    == .load 0 768 8 && loadSym w693.S0.mem 1 40 8 == .load 0 760 8) = true := by
  decide +kernel

theorem w693_ok3 : (loadSym w693.S0.mem 1 32 8 == .load 0 752 8 && loadSym w693.S0.mem 1 64 8 == .load 0 784 8 &&
    writesWithin w693.S0 [(0, 400, 408), (1, 0, 88)] && w693.S0.regions == [5456, 88, 16, 8] && keeps w693.S1 [.rbx,
    .rbp, .r10, .r11] && w693.S1.reg .rax == some (.load 0 408 8) && w693.S1.reg .rcx == some (.load 0 352 8) &&
    w693.S1.reg .rdx == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)))
    && w693.S1.reg .rsi == some (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)) && w693.S1.reg .rdi ==
    some (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8))
    (.lit 63))) (.lit 1152921504606846976)) (.lit 1))) = true := by
  decide +kernel

theorem w693_ok4 : (w693.S1.reg .rsp == some (.ptr 0 32) && w693.S1.reg .r8 == some (.load 0 192 8) && w693.S1.reg
    .r9 == some (.load 0 80 8) && w693.S1.reg .r12 == some (.load 0 144 8) && w693.S1.reg .r13 == some (.ptr 0 720)
    && w693.S1.reg .r14 == some (.bin .add .W64 (.load 0 400 8) (.lit 1)) && w693.S1.reg .r15 == some (.load 0 152
    8) && loadSym w693.S1.mem 0 1144 8 == .load 0 600 8 && loadSym w693.S1.mem 0 1136 8 == .load 0 592 8 && loadSym
    w693.S1.mem 0 1208 8 == .load 0 384 8) = true := by
  decide +kernel

theorem w693_ok5 : (loadSym w693.S1.mem 0 1200 8 == .load 0 376 8 && loadSym w693.S1.mem 0 1192 8 == .load 0 368 8
    && loadSym w693.S1.mem 0 1184 8 == .load 0 360 8 && loadSym w693.S1.mem 0 1216 8 == .load 0 392 8 && loadSym
    w693.S1.mem 0 1128 8 == .load 0 344 8 && loadSym w693.S1.mem 0 1120 8 == .load 0 336 8 && loadSym w693.S1.mem 0
    400 8 == .bin .add .W64 (.load 0 400 8) (.lit 1) && loadSym w693.S1.mem 1 80 8 == .load 0 104 8 && loadSym
    w693.S1.mem 1 72 8 == .bin .bzhi .W64 (.load 0 152 8) (.bin .and .W32 (.bin .merge .W8 (.reg .r15) (.un .trunc
    .W8 (.load 0 656 1))) (.lit 63)) && loadSym w693.S1.mem 1 24 8 == .load 0 744 8) = true := by
  decide +kernel

theorem w693_ok6 : (loadSym w693.S1.mem 1 16 8 == .load 0 736 8 && loadSym w693.S1.mem 1 8 8 == .load 0 728 8 &&
    loadSym w693.S1.mem 1 0 8 == .load 0 720 8 && loadSym w693.S1.mem 1 56 8 == .load 0 776 8 && loadSym w693.S1.mem
    1 48 8 == .load 0 768 8 && loadSym w693.S1.mem 1 40 8 == .load 0 760 8 && loadSym w693.S1.mem 1 32 8 == .load 0
    752 8 && loadSym w693.S1.mem 1 64 8 == .load 0 784 8 && writesWithin w693.S1 [(0, 400, 408), (0, 1120, 1152),
    (0, 1184, 1224), (1, 0, 88)] && w693.S1.regions == [5456, 88, 16, 8]) = true := by
  decide +kernel

theorem w693_ok7 : (keeps w693.S2 [.rbx, .rbp, .r10, .r11] && w693.S2.reg .rax == some (.load 0 408 8) &&
    w693.S2.reg .rcx == some (.load 0 352 8) && w693.S2.reg .rdx == some (.bin .shl .W64 (.lit 1) (.bin .and .W32
    (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) && w693.S2.reg .rsi == some (.bin .shr .W64 (.load 0 192 8) (.bin
    .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) && w693.S2.reg .rsp == some (.ptr 0 32) && w693.S2.reg
    .r8 == some (.load 0 192 8) && w693.S2.reg .r9 == some (.load 0 80 8) && w693.S2.reg .r12 == some (.load 0 144
    8) && w693.S2.reg .r13 == some (.ptr 0 720)) = true := by
  decide +kernel

theorem w693_ok8 : (w693.S2.reg .r14 == some (.bin .add .W64 (.load 0 400 8) (.lit 1)) && w693.S2.reg .r15 == some
    (.load 0 152 8) && loadSym w693.S2.mem 0 1144 8 == .load 0 600 8 && loadSym w693.S2.mem 0 1136 8 == .load 0 592
    8 && loadSym w693.S2.mem 0 1208 8 == .load 0 384 8 && loadSym w693.S2.mem 0 1200 8 == .load 0 376 8 && loadSym
    w693.S2.mem 0 1192 8 == .load 0 368 8 && loadSym w693.S2.mem 0 1184 8 == .load 0 360 8 && loadSym w693.S2.mem 0
    1216 8 == .load 0 392 8 && loadSym w693.S2.mem 0 1128 8 == .load 0 344 8) = true := by
  decide +kernel

theorem w693_ok9 : (loadSym w693.S2.mem 0 1120 8 == .load 0 336 8 && loadSym w693.S2.mem 0 400 8 == .bin .add .W64
    (.load 0 400 8) (.lit 1) && loadSym w693.S2.mem 1 80 8 == .load 0 104 8 && loadSym w693.S2.mem 1 72 8 == .bin
    .bzhi .W64 (.load 0 152 8) (.bin .and .W32 (.bin .merge .W8 (.reg .r15) (.un .trunc .W8 (.load 0 656 1))) (.lit
    63)) && loadSym w693.S2.mem 1 24 8 == .load 0 744 8 && loadSym w693.S2.mem 1 16 8 == .load 0 736 8 && loadSym
    w693.S2.mem 1 8 8 == .load 0 728 8 && loadSym w693.S2.mem 1 0 8 == .load 0 720 8 && loadSym w693.S2.mem 1 56 8
    == .load 0 776 8 && loadSym w693.S2.mem 1 48 8 == .load 0 768 8) = true := by
  decide +kernel

theorem w693_ok10 : (loadSym w693.S2.mem 1 40 8 == .load 0 760 8 && loadSym w693.S2.mem 1 32 8 == .load 0 752 8 &&
    loadSym w693.S2.mem 1 64 8 == .load 0 784 8 && writesWithin w693.S2 [(0, 400, 408), (0, 1120, 1152), (0, 1184,
    1224), (1, 0, 88)] && w693.S2.regions == [5456, 88, 16, 8] && keeps w693.S3 [.rbx, .rbp, .r10, .r11] &&
    w693.S3.reg .rax == some (.lit 0) && w693.S3.reg .rcx == some (.lit 8) && w693.S3.reg .rdx == some (.bin .shl
    .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) && w693.S3.reg .rsi == some (.bin
    .shr .W64 (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)))) = true := by
  decide +kernel

theorem w693_ok11 : (w693.S3.reg .rsp == some (.ptr 0 32) && w693.S3.reg .r8 == some (.load 0 192 8) && w693.S3.reg
    .r9 == some (.load 0 80 8) && w693.S3.reg .r12 == some (.load 0 144 8) && w693.S3.reg .r13 == some (.ptr 0 720)
    && w693.S3.reg .r14 == some (.bin .add .W64 (.load 0 400 8) (.lit 1)) && w693.S3.reg .r15 == some (.load 0 152
    8) && loadSym w693.S3.mem 0 864 8 == .lit 0 && loadSym w693.S3.mem 0 856 8 == .lit 8 && loadSym w693.S3.mem 0
    848 8 == .lit 0) = true := by
  decide +kernel

theorem w693_ok12 : (loadSym w693.S3.mem 0 840 8 == .lit 0 && loadSym w693.S3.mem 0 832 8 == .lit 8 && loadSym
    w693.S3.mem 0 824 8 == .lit 0 && loadSym w693.S3.mem 0 904 8 == .bin .shl .W64 (.lit 1) (.bin .and .W32 (.un
    .trunc .W32 (.load 0 408 8)) (.lit 63)) && loadSym w693.S3.mem 0 896 8 == .load 0 192 8 && loadSym w693.S3.mem 0
    888 8 == .load 2 8 8 && loadSym w693.S3.mem 0 880 8 == .load 2 0 8 && loadSym w693.S3.mem 0 872 8 == .lit
    18446744073709551615 && loadSym w693.S3.mem 0 816 8 == .load 0 80 8 && loadSym w693.S3.mem 0 808 8 == .load 0
    600 8) = true := by
  decide +kernel

theorem w693_ok13 : (loadSym w693.S3.mem 0 800 8 == .load 0 592 8 && loadSym w693.S3.mem 0 792 8 == .load 0 408 8 &&
    loadSym w693.S3.mem 0 784 8 == .bin .add .W64 (.load 0 400 8) (.lit 1) && loadSym w693.S3.mem 0 776 8 == .load 0
    392 8 && loadSym w693.S3.mem 0 768 8 == .load 0 384 8 && loadSym w693.S3.mem 0 760 8 == .load 0 376 8 && loadSym
    w693.S3.mem 0 752 8 == .load 0 368 8 && loadSym w693.S3.mem 0 744 8 == .load 0 360 8 && loadSym w693.S3.mem 0
    736 8 == .load 0 352 8 && loadSym w693.S3.mem 0 728 8 == .load 0 344 8) = true := by
  decide +kernel

theorem w693_ok14 : (loadSym w693.S3.mem 0 720 8 == .load 0 336 8 && loadSym w693.S3.mem 0 1144 8 == .load 0 600 8
    && loadSym w693.S3.mem 0 1136 8 == .load 0 592 8 && loadSym w693.S3.mem 0 1208 8 == .load 0 384 8 && loadSym
    w693.S3.mem 0 1200 8 == .load 0 376 8 && loadSym w693.S3.mem 0 1192 8 == .load 0 368 8 && loadSym w693.S3.mem 0
    1184 8 == .load 0 360 8 && loadSym w693.S3.mem 0 1216 8 == .load 0 392 8 && loadSym w693.S3.mem 0 1128 8 ==
    .load 0 344 8 && loadSym w693.S3.mem 0 1120 8 == .load 0 336 8) = true := by
  decide +kernel

theorem w693_ok15 : (loadSym w693.S3.mem 0 400 8 == .bin .add .W64 (.load 0 400 8) (.lit 1) && loadSym w693.S3.mem 1
    80 8 == .load 0 104 8 && loadSym w693.S3.mem 1 72 8 == .bin .bzhi .W64 (.load 0 152 8) (.bin .and .W32 (.bin
    .merge .W8 (.reg .r15) (.un .trunc .W8 (.load 0 656 1))) (.lit 63)) && loadSym w693.S3.mem 1 24 8 == .load 0 744
    8 && loadSym w693.S3.mem 1 16 8 == .load 0 736 8 && loadSym w693.S3.mem 1 8 8 == .load 0 728 8 && loadSym
    w693.S3.mem 1 0 8 == .load 0 720 8 && loadSym w693.S3.mem 1 56 8 == .load 0 776 8 && loadSym w693.S3.mem 1 48 8
    == .load 0 768 8 && loadSym w693.S3.mem 1 40 8 == .load 0 760 8) = true := by
  decide +kernel

theorem w693_ok16 : (loadSym w693.S3.mem 1 32 8 == .load 0 752 8 && loadSym w693.S3.mem 1 64 8 == .load 0 784 8 &&
    writesWithin w693.S3 [(0, 400, 408), (0, 720, 912), (0, 1120, 1152), (0, 1184, 1224), (1, 0, 88)] &&
    w693.S3.regions == [5456, 88, 16, 8] && keeps w693.S4 [.rbx, .rbp, .r10, .r11] && w693.S4.reg .rax == some
    (.load 3 0 8) && w693.S4.reg .rcx == some (.lit 8) && w693.S4.reg .rdx == some (.lit 192) && w693.S4.reg .rsi ==
    some (.ptr 0 720) && w693.S4.reg .rdi == some (.ptr 0 336)) = true := by
  decide +kernel

theorem w693_ok17 : (w693.S4.reg .rsp == some (.ptr 0 24) && w693.S4.reg .r8 == some (.load 0 192 8) && w693.S4.reg
    .r9 == some (.load 0 80 8) && w693.S4.reg .r12 == some (.load 0 144 8) && w693.S4.reg .r13 == some (.ptr 0 720)
    && w693.S4.reg .r14 == some (.bin .add .W64 (.load 0 400 8) (.lit 1)) && w693.S4.reg .r15 == some (.load 0 152
    8) && loadSym w693.S4.mem 0 24 8 == .retAddr && loadSym w693.S4.mem 0 192 8 == .load 3 0 8 && loadSym
    w693.S4.mem 0 864 8 == .lit 0) = true := by
  decide +kernel

theorem w693_ok18 : (loadSym w693.S4.mem 0 856 8 == .lit 8 && loadSym w693.S4.mem 0 848 8 == .lit 0 && loadSym
    w693.S4.mem 0 840 8 == .lit 0 && loadSym w693.S4.mem 0 832 8 == .lit 8 && loadSym w693.S4.mem 0 824 8 == .lit 0
    && loadSym w693.S4.mem 0 904 8 == .bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8))
    (.lit 63)) && loadSym w693.S4.mem 0 896 8 == .load 0 192 8 && loadSym w693.S4.mem 0 888 8 == .load 2 8 8 &&
    loadSym w693.S4.mem 0 880 8 == .load 2 0 8 && loadSym w693.S4.mem 0 872 8 == .lit 18446744073709551615) = true
    := by
  decide +kernel

theorem w693_ok19 : (loadSym w693.S4.mem 0 816 8 == .load 0 80 8 && loadSym w693.S4.mem 0 808 8 == .load 0 600 8 &&
    loadSym w693.S4.mem 0 800 8 == .load 0 592 8 && loadSym w693.S4.mem 0 792 8 == .load 0 408 8 && loadSym
    w693.S4.mem 0 784 8 == .bin .add .W64 (.load 0 400 8) (.lit 1) && loadSym w693.S4.mem 0 776 8 == .load 0 392 8
    && loadSym w693.S4.mem 0 768 8 == .load 0 384 8 && loadSym w693.S4.mem 0 760 8 == .load 0 376 8 && loadSym
    w693.S4.mem 0 752 8 == .load 0 368 8 && loadSym w693.S4.mem 0 744 8 == .load 0 360 8) = true := by
  decide +kernel

theorem w693_ok20 : (loadSym w693.S4.mem 0 736 8 == .load 0 352 8 && loadSym w693.S4.mem 0 728 8 == .load 0 344 8 &&
    loadSym w693.S4.mem 0 720 8 == .load 0 336 8 && loadSym w693.S4.mem 0 1144 8 == .load 0 600 8 && loadSym
    w693.S4.mem 0 1136 8 == .load 0 592 8 && loadSym w693.S4.mem 0 1208 8 == .load 0 384 8 && loadSym w693.S4.mem 0
    1200 8 == .load 0 376 8 && loadSym w693.S4.mem 0 1192 8 == .load 0 368 8 && loadSym w693.S4.mem 0 1184 8 ==
    .load 0 360 8 && loadSym w693.S4.mem 0 1216 8 == .load 0 392 8) = true := by
  decide +kernel

theorem w693_ok21 : (loadSym w693.S4.mem 0 1128 8 == .load 0 344 8 && loadSym w693.S4.mem 0 1120 8 == .load 0 336 8
    && loadSym w693.S4.mem 0 400 8 == .bin .add .W64 (.load 0 400 8) (.lit 1) && loadSym w693.S4.mem 1 80 8 == .load
    0 104 8 && loadSym w693.S4.mem 1 72 8 == .bin .bzhi .W64 (.load 0 152 8) (.bin .and .W32 (.bin .merge .W8 (.reg
    .r15) (.un .trunc .W8 (.load 0 656 1))) (.lit 63)) && loadSym w693.S4.mem 1 24 8 == .load 0 744 8 && loadSym
    w693.S4.mem 1 16 8 == .load 0 736 8 && loadSym w693.S4.mem 1 8 8 == .load 0 728 8 && loadSym w693.S4.mem 1 0 8
    == .load 0 720 8 && loadSym w693.S4.mem 1 56 8 == .load 0 776 8) = true := by
  decide +kernel

theorem w693_ok22 : (loadSym w693.S4.mem 1 48 8 == .load 0 768 8 && loadSym w693.S4.mem 1 40 8 == .load 0 760 8 &&
    loadSym w693.S4.mem 1 32 8 == .load 0 752 8 && loadSym w693.S4.mem 1 64 8 == .load 0 784 8 && writesWithin
    w693.S4 [(0, 24, 32), (0, 192, 200), (0, 400, 408), (0, 720, 912), (0, 1120, 1152), (0, 1184, 1224), (1, 0, 88)]
    && w693.S4.regions == [5456, 88, 16, 8] && keeps w693.S5 [.rbx, .rbp, .r10, .r11] && w693.S5.reg .rax == some
    (.load 3 0 8) && w693.S5.reg .rcx == some (.lit 8) && w693.S5.reg .rdx == some (.bin .shl .W64 (.lit 1) (.bin
    .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)))) = true := by
  decide +kernel

theorem w693_ok23 : (w693.S5.reg .rsi == some (.bin .shr .W64 (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32
    (.load 0 408 8)) (.lit 63))) && w693.S5.reg .rsp == some (.ptr 0 32) && w693.S5.reg .r8 == some (.load 0 192 8)
    && w693.S5.reg .r9 == some (.load 0 80 8) && w693.S5.reg .r12 == some (.ptr 0 336) && w693.S5.reg .r13 == some
    (.ptr 0 720) && w693.S5.reg .r14 == some (.ptr 0 872) && w693.S5.reg .r15 == some (.lit 0) && loadSym
    w693.S5.mem 0 192 8 == .load 3 0 8 && loadSym w693.S5.mem 0 864 8 == .lit 0) = true := by
  decide +kernel

theorem w693_ok24 : (loadSym w693.S5.mem 0 856 8 == .lit 8 && loadSym w693.S5.mem 0 848 8 == .lit 0 && loadSym
    w693.S5.mem 0 840 8 == .lit 0 && loadSym w693.S5.mem 0 832 8 == .lit 8 && loadSym w693.S5.mem 0 824 8 == .lit 0
    && loadSym w693.S5.mem 0 904 8 == .bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8))
    (.lit 63)) && loadSym w693.S5.mem 0 896 8 == .load 0 192 8 && loadSym w693.S5.mem 0 888 8 == .load 2 8 8 &&
    loadSym w693.S5.mem 0 880 8 == .load 2 0 8 && loadSym w693.S5.mem 0 872 8 == .lit 18446744073709551615) = true
    := by
  decide +kernel

theorem w693_ok25 : (loadSym w693.S5.mem 0 816 8 == .load 0 80 8 && loadSym w693.S5.mem 0 808 8 == .load 0 600 8 &&
    loadSym w693.S5.mem 0 800 8 == .load 0 592 8 && loadSym w693.S5.mem 0 792 8 == .load 0 408 8 && loadSym
    w693.S5.mem 0 784 8 == .bin .add .W64 (.load 0 400 8) (.lit 1) && loadSym w693.S5.mem 0 776 8 == .load 0 392 8
    && loadSym w693.S5.mem 0 768 8 == .load 0 384 8 && loadSym w693.S5.mem 0 760 8 == .load 0 376 8 && loadSym
    w693.S5.mem 0 752 8 == .load 0 368 8 && loadSym w693.S5.mem 0 744 8 == .load 0 360 8) = true := by
  decide +kernel

theorem w693_ok26 : (loadSym w693.S5.mem 0 736 8 == .load 0 352 8 && loadSym w693.S5.mem 0 728 8 == .load 0 344 8 &&
    loadSym w693.S5.mem 0 720 8 == .load 0 336 8 && loadSym w693.S5.mem 0 1144 8 == .load 0 600 8 && loadSym
    w693.S5.mem 0 1136 8 == .load 0 592 8 && loadSym w693.S5.mem 0 1208 8 == .load 0 384 8 && loadSym w693.S5.mem 0
    1200 8 == .load 0 376 8 && loadSym w693.S5.mem 0 1192 8 == .load 0 368 8 && loadSym w693.S5.mem 0 1184 8 ==
    .load 0 360 8 && loadSym w693.S5.mem 0 1216 8 == .load 0 392 8) = true := by
  decide +kernel

theorem w693_ok27 : (loadSym w693.S5.mem 0 1128 8 == .load 0 344 8 && loadSym w693.S5.mem 0 1120 8 == .load 0 336 8
    && loadSym w693.S5.mem 0 400 8 == .bin .add .W64 (.load 0 400 8) (.lit 1) && loadSym w693.S5.mem 1 80 8 == .load
    0 104 8 && loadSym w693.S5.mem 1 72 8 == .bin .bzhi .W64 (.load 0 152 8) (.bin .and .W32 (.bin .merge .W8 (.reg
    .r15) (.un .trunc .W8 (.load 0 656 1))) (.lit 63)) && loadSym w693.S5.mem 1 24 8 == .load 0 744 8 && loadSym
    w693.S5.mem 1 16 8 == .load 0 736 8 && loadSym w693.S5.mem 1 8 8 == .load 0 728 8 && loadSym w693.S5.mem 1 0 8
    == .load 0 720 8 && loadSym w693.S5.mem 1 56 8 == .load 0 776 8) = true := by
  decide +kernel

theorem w693_ok28 : (loadSym w693.S5.mem 1 48 8 == .load 0 768 8 && loadSym w693.S5.mem 1 40 8 == .load 0 760 8 &&
    loadSym w693.S5.mem 1 32 8 == .load 0 752 8 && loadSym w693.S5.mem 1 64 8 == .load 0 784 8 && writesWithin
    w693.S5 [(0, 192, 200), (0, 400, 408), (0, 720, 912), (0, 1120, 1152), (0, 1184, 1224), (1, 0, 88)] &&
    w693.S5.regions == [5456, 88, 16, 8] && keeps w693.S6 [.rbx, .rbp, .r8, .r9, .r10, .r11] && w693.S6.reg .rax ==
    some (.load 0 104 8) && w693.S6.reg .rcx == some (.load 0 392 8) && w693.S6.reg .rdx == some (.bin .mul .W64
    (.load 0 400 8) (.lit 88))) = true := by
  decide +kernel

theorem w693_ok29 : (w693.S6.reg .rsi == some (.load 0 784 8) && w693.S6.reg .rdi == some (.reg .rbx) && w693.S6.reg
    .rsp == some (.ptr 0 24) && w693.S6.reg .r12 == some (.load 0 144 8) && w693.S6.reg .r13 == some (.ptr 0 720) &&
    w693.S6.reg .r14 == some (.bin .add .W64 (.load 0 400 8) (.lit 1)) && w693.S6.reg .r15 == some (.load 0 152 8)
    && loadSym w693.S6.mem 0 24 8 == .retAddr && loadSym w693.S6.mem 0 400 8 == .bin .add .W64 (.load 0 400 8) (.lit
    1) && loadSym w693.S6.mem 1 80 8 == .load 0 104 8) = true := by
  decide +kernel

theorem w693_ok30 : (loadSym w693.S6.mem 1 72 8 == .bin .bzhi .W64 (.load 0 152 8) (.bin .and .W32 (.bin .merge .W8
    (.reg .r15) (.un .trunc .W8 (.load 0 656 1))) (.lit 63)) && loadSym w693.S6.mem 1 24 8 == .load 0 744 8 &&
    loadSym w693.S6.mem 1 16 8 == .load 0 736 8 && loadSym w693.S6.mem 1 8 8 == .load 0 728 8 && loadSym w693.S6.mem
    1 0 8 == .load 0 720 8 && loadSym w693.S6.mem 1 56 8 == .load 0 776 8 && loadSym w693.S6.mem 1 48 8 == .load 0
    768 8 && loadSym w693.S6.mem 1 40 8 == .load 0 760 8 && loadSym w693.S6.mem 1 32 8 == .load 0 752 8 && loadSym
    w693.S6.mem 1 64 8 == .load 0 784 8) = true := by
  decide +kernel

theorem w693_ok31 : (writesWithin w693.S6 [(0, 24, 32), (0, 400, 408), (1, 0, 88)] && w693.S6.regions == [5456, 88,
    16, 8] && keeps w693.S7 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11] && w693.S7.reg .rdi == some
    (.ptr 0 384) && w693.S7.reg .rsp == some (.ptr 0 24) && w693.S7.reg .r12 == some (.load 0 144 8) && w693.S7.reg
    .r13 == some (.ptr 0 720) && w693.S7.reg .r14 == some (.load 0 400 8) && w693.S7.reg .r15 == some (.bin .merge
    .W8 (.reg .r15) (.un .trunc .W8 (.load 0 656 1))) && loadSym w693.S7.mem 0 24 8 == .retAddr) = true := by
  decide +kernel

theorem w693_ok32 : (writesWithin w693.S7 [(0, 24, 32)] && w693.S7.regions == [5456, 88, 16, 8]) = true := by
  decide +kernel


end

end X86.Pilot.StackOpenWalksW3
