module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym

/-!
# `stack_open::open`: the walks from directives 1984 to 2120

From `scripts/walkgen.py Stack_open_open` (its draft's walks starting in this range, the cuts of the whole function).
Region 0 is the stack, 5456 bytes up to the return address's end (the body's RSP, `B m`, at 32), each walk's decided
check (`wI_ok`) its leaves' registers, writes and regions.
-/

namespace X86.Pilot.StackOpenWalksW12

open X86.Sym X86.Code.F.Stack_open_open

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w1984` from directive 1984, `.LStack_open_open_251:`; regions 1 at `.bin .add .W64 (.reg .rdx) (.bin
.mul .W64 (.reg .r13) (.lit 8))`, 2 at `.load 0 688 8`, 3 at `.load 0 136 8`, 4 at `.bin .add .W64 (.load 3
264 8) (.bin .mul .W64 (.bin .add .W64 (.load 3 272 8) (.bin .mul .W64 (.load 3 272 8) (.lit 2))) (.lit 8))`. -/
def S1984 : SState := (((((init [5456, 8, 24, 280, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64
    (.reg .rdx) (.bin .mul .W64 (.reg .r13) (.lit 8))) 1 0).withAlias (.load 0 688 8) 2 0).withAlias (.load 0 136 8) 3
    0).withAlias (.bin .add .W64 (.load 3 264 8) (.bin .mul .W64 (.bin .add .W64 (.load 3 272 8) (.bin .mul .W64
    (.load 3 272 8) (.lit 2))) (.lit 8))) 4 0
/-- Walk `w1997` from directive 1997, `movq %r13, %r9`; regions 1 at `.bin .add .W64 (.load 0 1304 8) (.bin .mul
.W64 (.load 0 56 8) (.lit 8))`, 2 at `.load 0 688 8`, 3 at `.load 0 136 8`, 4 at `.bin .add .W64 (.load 3 264
8) (.bin .mul .W64 (.bin .add .W64 (.load 3 272 8) (.bin .mul .W64 (.load 3 272 8) (.lit 2))) (.lit 8))`. -/
def S1997 : SState := (((((init [5456, 8, 24, 280, 24] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0
    4).withAlias (.bin .add .W64 (.load 0 1304 8) (.bin .mul .W64 (.load 0 56 8) (.lit 8))) 1 0).withAlias (.load 0
    688 8) 2 0).withAlias (.load 0 136 8) 3 0).withAlias (.bin .add .W64 (.load 3 264 8) (.bin .mul .W64 (.bin .add
    .W64 (.load 3 272 8) (.bin .mul .W64 (.load 3 272 8) (.lit 2))) (.lit 8))) 4 0
/-- Walk `w2045` from directive 2045, `movq 24(%rsp), %rdx`; regions 1 at `.load 0 136 8`, 2 at `.bin .add .W64
(.load 1 264 8) (.bin .mul .W64 (.bin .add .W64 (.load 1 272 8) (.bin .mul .W64 (.load 1 272 8) (.lit 2)))
(.lit 8))`. -/
def S2045 : SState := (((init [5456, 280, 24] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4).withAlias (.load
    0 136 8) 1 0).withAlias (.bin .add .W64 (.load 1 264 8) (.bin .mul .W64 (.bin .add .W64 (.load 1 272 8) (.bin .mul
    .W64 (.load 1 272 8) (.lit 2))) (.lit 8))) 2 0
/-- Walk `w2086` from directive 2086, `.LStack_open_open_258:`; regions 1 at `.bin .add .W64 (.reg .rdx) (.bin
.mul .W64 (.reg .rax) (.lit 8))`. -/
def S2086 : SState := ((init [5456, 8] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rax) (.lit 8))) 1 0
/-- Walk `w2106` from directive 2106, `movq %rbx, %rcx`. -/
def S2106 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w2120` from directive 2120, `.LStack_open_open_266:`; regions 1 at `.bin .add .W64 (.reg .rax) (.bin
.mul .W64 (.reg .rcx) (.lit 8))`. -/
def S2120 : SState := ((init [5456, 8] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .rax) (.bin
    .mul .W64 (.reg .rcx) (.lit 8))) 1 0

sym_walk w1984 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1984 S1984
sym_walk w1997 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1997 S1997
sym_walk w2045 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2045 S2045
sym_walk w2086 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2086 S2086
sym_walk w2106 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2106 S2106
sym_walk w2120 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2120 S2120

theorem w1984_ok : (keeps w1984.S0 [.rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r15] &&
    w1984.S0.reg .rax == some (.tern .shrd .W64 (.reg .r15) (.reg .rbx) (.un .trunc .W32 (.reg .r14))) &&
    w1984.S0.reg .rcx == some (.un .trunc .W32 (.reg .r14)) &&
    w1984.S0.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) && w1984.S0.reg .rsp == some (.ptr 0 32) &&
    w1984.S0.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    w1984.S0.reg .r14 == some (.bin .add .W64 (.reg .rdi) (.reg .r14)) &&
    loadSym w1984.S0.mem 0 1312 8 == .bin .add .W64 (.reg .r13) (.lit 1) &&
    writesWithin w1984.S0 [(0, 1312, 1320), (1, 0, 8)] && w1984.S0.regions == [5456, 8, 24, 280, 24] &&
    keeps w1984.S1 [.rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1984.S1.reg .rax == some (.tern .shrd .W64 (.reg .r15) (.reg .rbx) (.un .trunc .W32 (.reg .r14))) &&
    w1984.S1.reg .rcx == some (.un .trunc .W32 (.reg .r14)) && w1984.S1.reg .rbp == some (.ptr 0 376) &&
    w1984.S1.reg .rsp == some (.ptr 0 32) && w1984.S1.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    w1984.S1.reg .r14 == some (.load 0 112 8) && w1984.S1.reg .r15 == some (.load 0 136 8) &&
    loadSym w1984.S1.mem 0 1312 8 == .bin .add .W64 (.reg .r13) (.lit 1) &&
    writesWithin w1984.S1 [(0, 1312, 1320), (1, 0, 8)] && w1984.S1.regions == [5456, 8, 24, 280, 24] &&
    keeps w1984.S2 [.rbx, .rdi, .r8, .r9, .r10, .r11] &&
    w1984.S2.reg .rax == some (.tern .shrd .W64 (.reg .r15) (.reg .rbx) (.un .trunc .W32 (.reg .r14))) &&
    w1984.S2.reg .rcx == some (.un .trunc .W32 (.reg .r14)) && w1984.S2.reg .rdx == some (.load 0 1304 8) &&
    w1984.S2.reg .rsi == some (.load 0 1296 8) && w1984.S2.reg .rbp == some (.ptr 0 376) &&
    w1984.S2.reg .rsp == some (.ptr 0 32) && w1984.S2.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    w1984.S2.reg .r14 == some (.load 0 112 8) && w1984.S2.reg .r15 == some (.load 0 136 8) &&
    loadSym w1984.S2.mem 0 1312 8 == .bin .add .W64 (.reg .r13) (.lit 1) &&
    writesWithin w1984.S2 [(0, 1312, 1320), (1, 0, 8)] && w1984.S2.regions == [5456, 8, 24, 280, 24] &&
    keeps w1984.S3 [.rdi, .r8, .r9, .r10, .r11] && w1984.S3.reg .rax == some (.un .popcnt .W64 (.load 2 16 8)) &&
    w1984.S3.reg .rbx == some (.load 2 16 8) && w1984.S3.reg .rcx == some (.un .trunc .W32 (.reg .r14)) &&
    w1984.S3.reg .rdx == some (.load 0 1304 8) && w1984.S3.reg .rsi == some (.load 0 1296 8) &&
    w1984.S3.reg .rbp == some (.ptr 0 376) && w1984.S3.reg .rsp == some (.ptr 0 32) &&
    w1984.S3.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w1984.S3.reg .r14 == some (.load 0 112 8) &&
    w1984.S3.reg .r15 == some (.load 0 136 8) &&
    loadSym w1984.S3.mem 0 1312 8 == .bin .add .W64 (.reg .r13) (.lit 1) &&
    writesWithin w1984.S3 [(0, 1312, 1320), (1, 0, 8)] && w1984.S3.regions == [5456, 8, 24, 280, 24] &&
    keeps w1984.S4 [.rdi, .r8, .r9, .r10, .r11] && w1984.S4.reg .rax == some (.lit 164703072086692425) &&
    w1984.S4.reg .rbx == some (.load 2 16 8) && w1984.S4.reg .rcx == some (.un .trunc .W32 (.reg .r14)) &&
    w1984.S4.reg .rdx == some (.load 0 1304 8) && w1984.S4.reg .rsi == some (.load 0 1296 8) &&
    w1984.S4.reg .rbp == some (.ptr 0 376) && w1984.S4.reg .rsp == some (.ptr 0 32) &&
    w1984.S4.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w1984.S4.reg .r14 == some (.load 0 112 8) &&
    w1984.S4.reg .r15 == some (.load 0 136 8) &&
    loadSym w1984.S4.mem 0 1312 8 == .bin .add .W64 (.reg .r13) (.lit 1) &&
    writesWithin w1984.S4 [(0, 1312, 1320), (1, 0, 8)] && w1984.S4.regions == [5456, 8, 24, 280, 24] &&
    keeps w1984.S5 [.r10, .r11] && w1984.S5.reg .rax == some (.load 0 120 8) &&
    w1984.S5.reg .rbx == some (.ptr 0 1296) && w1984.S5.reg .rcx == some (.ptr 0 336) &&
    w1984.S5.reg .rdx == some (.ptr 0 224) && w1984.S5.reg .rsi == some (.load 0 136 8) &&
    w1984.S5.reg .rdi == some (.ptr 0 1296) && w1984.S5.reg .rbp == some (.ptr 0 376) &&
    w1984.S5.reg .rsp == some (.ptr 0 8) && w1984.S5.reg .r8 == some (.lit 1) && w1984.S5.reg .r9 == some (.lit 1) &&
    w1984.S5.reg .r12 == some (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) &&
    w1984.S5.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w1984.S5.reg .r14 == some (.load 0 136 8) &&
    w1984.S5.reg .r15 == some (.load 0 160 8) && loadSym w1984.S5.mem 0 8 8 == .retAddr &&
    loadSym w1984.S5.mem 0 16 8 == .lit 0 && loadSym w1984.S5.mem 0 352 8 == .load 0 120 8 &&
    loadSym w1984.S5.mem 0 344 8 == .load 0 96 8 && loadSym w1984.S5.mem 0 336 8 == .load 0 80 8 &&
loadSym w1984.S5.mem 0 240 8 == .ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8))
      (.load 0 88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8) &&
    loadSym w1984.S5.mem 0 232 8 == .load 0 72 8 && loadSym w1984.S5.mem 0 224 8 == .load 0 104 8 &&
    loadSym w1984.S5.mem 3 272 8 == .bin .add .W64 (.load 3 272 8) (.lit 1) &&
    loadSym w1984.S5.mem 4 8 8 == .lit 8 && loadSym w1984.S5.mem 4 0 8 == .lit 0 &&
    loadSym w1984.S5.mem 4 16 8 == .lit 0 && loadSym w1984.S5.mem 0 1312 8 == .lit 0 &&
    loadSym w1984.S5.mem 0 1304 8 == .lit 8 && loadSym w1984.S5.mem 0 1296 8 == .lit 0 &&
    loadSym w1984.S5.mem 0 608 8 == .lit 0 && loadSym w1984.S5.mem 0 600 8 == .lit 8 &&
    loadSym w1984.S5.mem 0 592 8 == .lit 0 && loadSym w1984.S5.mem 0 40 8 == .load 0 1296 8 &&
    loadSym w1984.S5.mem 0 56 8 == .load 0 1304 8 &&
writesWithin w1984.S5 [(0, 8, 24), (0, 40, 48), (0, 56, 64), (0, 224, 248), (0, 336, 360), (0, 592, 616), (0, 1296,
      1320), (1, 0, 8), (3, 272, 280), (4, 0, 24)] && w1984.S5.regions == [5456, 8, 24, 280, 24] &&
    keeps w1984.S6 [.r8, .r9, .r10, .r11] && w1984.S6.reg .rax == some (.lit 9223372036854775808) &&
    w1984.S6.reg .rbx == some (.bin .add .W64 (.load 3 272 8) (.lit 1)) &&
w1984.S6.reg .rcx == some (.ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0
      88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8)) &&
    w1984.S6.reg .rdx == some (.lit 0) && w1984.S6.reg .rsi == some (.load 0 96 8) &&
    w1984.S6.reg .rdi == some (.load 0 136 8) && w1984.S6.reg .rbp == some (.ptr 0 376) &&
    w1984.S6.reg .rsp == some (.ptr 0 24) &&
    w1984.S6.reg .r12 == some (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) &&
    w1984.S6.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w1984.S6.reg .r14 == some (.load 0 136 8) &&
    w1984.S6.reg .r15 == some (.load 0 160 8) && loadSym w1984.S6.mem 0 24 8 == .retAddr &&
loadSym w1984.S6.mem 0 88 8 == .ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load
      0 88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8) &&
    loadSym w1984.S6.mem 3 272 8 == .bin .add .W64 (.load 3 272 8) (.lit 1) &&
    loadSym w1984.S6.mem 4 8 8 == .lit 8 && loadSym w1984.S6.mem 4 0 8 == .lit 0 &&
    loadSym w1984.S6.mem 4 16 8 == .lit 0 && loadSym w1984.S6.mem 0 1312 8 == .lit 0 &&
    loadSym w1984.S6.mem 0 1304 8 == .lit 8 && loadSym w1984.S6.mem 0 1296 8 == .lit 0 &&
    loadSym w1984.S6.mem 0 608 8 == .lit 0 && loadSym w1984.S6.mem 0 600 8 == .lit 8 &&
    loadSym w1984.S6.mem 0 592 8 == .lit 0 && loadSym w1984.S6.mem 0 40 8 == .load 0 1296 8 &&
    loadSym w1984.S6.mem 0 56 8 == .load 0 1304 8 &&
writesWithin w1984.S6 [(0, 24, 32), (0, 40, 48), (0, 56, 64), (0, 88, 96), (0, 592, 616), (0, 1296, 1320), (1, 0, 8),
      (3, 272, 280), (4, 0, 24)] && w1984.S6.regions == [5456, 8, 24, 280, 24] &&
    keeps w1984.S7 [.r8, .r9, .r10, .r11] && w1984.S7.reg .rax == some (.lit 0) &&
    w1984.S7.reg .rbx == some (.load 3 272 8) && w1984.S7.reg .rcx == some (.lit 0) &&
    w1984.S7.reg .rdx == some (.load 0 1304 8) && w1984.S7.reg .rsi == some (.load 0 1296 8) &&
    w1984.S7.reg .rdi == some (.load 0 208 8) && w1984.S7.reg .rbp == some (.ptr 0 376) &&
    w1984.S7.reg .rsp == some (.ptr 0 24) && w1984.S7.reg .r12 == some (.load 0 712 8) &&
    w1984.S7.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w1984.S7.reg .r14 == some (.load 0 136 8) &&
    w1984.S7.reg .r15 == some (.load 0 136 8) && loadSym w1984.S7.mem 0 24 8 == .retAddr &&
    loadSym w1984.S7.mem 0 1312 8 == .lit 0 && loadSym w1984.S7.mem 0 1304 8 == .lit 8 &&
    loadSym w1984.S7.mem 0 1296 8 == .lit 0 && loadSym w1984.S7.mem 0 608 8 == .lit 0 &&
    loadSym w1984.S7.mem 0 600 8 == .lit 8 && loadSym w1984.S7.mem 0 592 8 == .lit 0 &&
    loadSym w1984.S7.mem 0 40 8 == .load 0 1296 8 && loadSym w1984.S7.mem 0 56 8 == .load 0 1304 8 &&
    writesWithin w1984.S7 [(0, 24, 32), (0, 40, 48), (0, 56, 64), (0, 592, 616), (0, 1296, 1320), (1, 0, 8)] &&
    w1984.S7.regions == [5456, 8, 24, 280, 24] && keeps w1984.S8 [.r9, .r10, .r11] &&
    w1984.S8.reg .rax == some (.lit 0) &&
    w1984.S8.reg .rbx == some (.bin .sub .W64 (.load 0 712 8) (.load 0 704 8)) &&
    w1984.S8.reg .rdx == some (.load 0 1304 8) && w1984.S8.reg .rsi == some (.load 0 672 8) &&
    w1984.S8.reg .rdi == some (.bin .mul .W64 (.bin .sub .W64 (.load 0 712 8) (.load 0 704 8)) (.lit 8)) &&
    w1984.S8.reg .rbp == some (.ptr 0 376) && w1984.S8.reg .rsp == some (.ptr 0 32) &&
    w1984.S8.reg .r8 == some (.load 0 696 8) && w1984.S8.reg .r12 == some (.load 0 712 8) &&
    w1984.S8.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    w1984.S8.reg .r14 == some (.un .tzcnt .W64 (.load 2 16 8)) && w1984.S8.reg .r15 == some (.load 0 704 8) &&
    loadSym w1984.S8.mem 0 936 8 == .bin .add .W64 (.lit 16) (.load 0 688 8) &&
    loadSym w1984.S8.mem 0 112 8 == .load 0 712 8 && loadSym w1984.S8.mem 0 944 8 == .load 0 664 8 &&
    loadSym w1984.S8.mem 0 952 8 == .bin .shl .W32 (.un .trunc .W32 (.un .tzcnt .W64 (.load 2 16 8))) (.lit 5) &&
    loadSym w1984.S8.mem 0 184 8 == .lit 8 && loadSym w1984.S8.mem 0 608 8 == .lit 0 &&
    loadSym w1984.S8.mem 0 600 8 == .lit 8 && loadSym w1984.S8.mem 0 592 8 == .lit 0 &&
    loadSym w1984.S8.mem 0 40 8 == .load 0 1296 8 && loadSym w1984.S8.mem 0 56 8 == .load 0 1304 8 &&
    loadSym w1984.S8.mem 0 1312 8 == .bin .add .W64 (.reg .r13) (.lit 1) &&
writesWithin w1984.S8 [(0, 40, 48), (0, 56, 64), (0, 112, 120), (0, 184, 193), (0, 592, 616), (0, 936, 960), (0, 1312,
      1320), (1, 0, 8)] && w1984.S8.regions == [5456, 8, 24, 280, 24] && keeps w1984.S9 [.r8, .r9, .r10, .r11] &&
    w1984.S9.reg .rax == some (.lit 164703072086692425) && w1984.S9.reg .rbx == some (.load 2 16 8) &&
    w1984.S9.reg .rcx == some (.un .trunc .W32 (.reg .r14)) && w1984.S9.reg .rdx == some (.load 0 1304 8) &&
    w1984.S9.reg .rsi == some (.lit 8) &&
    w1984.S9.reg .rdi == some (.bin .mul .W64 (.bin .add .W64 (.reg .r13) (.lit 1)) (.lit 56)) &&
    w1984.S9.reg .rbp == some (.ptr 0 376) && w1984.S9.reg .rsp == some (.ptr 0 24) &&
    w1984.S9.reg .r12 == some (.load 0 712 8) && w1984.S9.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    w1984.S9.reg .r14 == some (.load 0 112 8) && w1984.S9.reg .r15 == some (.load 0 136 8) &&
    loadSym w1984.S9.mem 0 24 8 == .retAddr && loadSym w1984.S9.mem 0 40 8 == .load 0 1296 8 &&
    loadSym w1984.S9.mem 0 56 8 == .load 0 1304 8 &&
    loadSym w1984.S9.mem 0 1312 8 == .bin .add .W64 (.reg .r13) (.lit 1) &&
    writesWithin w1984.S9 [(0, 24, 32), (0, 40, 48), (0, 56, 64), (0, 1312, 1320), (1, 0, 8)] &&
    w1984.S9.regions == [5456, 8, 24, 280, 24] &&
    keeps w1984.S10 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w1984.S10.reg .rax == some (.tern .shrd .W64 (.reg .r15) (.reg .rbx) (.un .trunc .W32 (.reg .r14))) &&
    w1984.S10.reg .rcx == some (.un .trunc .W32 (.reg .r14)) && w1984.S10.reg .rdi == some (.ptr 0 1296) &&
    w1984.S10.reg .rsp == some (.ptr 0 24) && w1984.S10.reg .r13 == some (.reg .r9) &&
    loadSym w1984.S10.mem 0 24 8 == .retAddr && loadSym w1984.S10.mem 0 56 8 == .reg .r13 &&
    writesWithin w1984.S10 [(0, 24, 32), (0, 56, 64)] && w1984.S10.regions == [5456, 8, 24, 280, 24]) = true := by
  decide +kernel

theorem w1997_ok : (keeps w1997.S0 [.rax, .rbx, .rcx, .r8, .r10, .r11, .r15] &&
    w1997.S0.reg .rdx == some (.load 0 1304 8) && w1997.S0.reg .rsi == some (.load 0 1296 8) &&
    w1997.S0.reg .rdi == some (.load 0 48 8) && w1997.S0.reg .rbp == some (.ptr 0 377) &&
    w1997.S0.reg .rsp == some (.ptr 0 32) && w1997.S0.reg .r9 == some (.reg .r13) &&
    w1997.S0.reg .r12 == some (.bin .and .W64 (.reg .r12) (.load 0 40 8)) &&
    w1997.S0.reg .r13 == some (.bin .add .W64 (.load 0 56 8) (.lit 1)) &&
    w1997.S0.reg .r14 == some (.bin .add .W64 (.load 0 48 8) (.reg .r14)) &&
    loadSym w1997.S0.mem 0 1312 8 == .bin .add .W64 (.load 0 56 8) (.lit 1) &&
    loadSym w1997.S0.mem 1 0 8 == .bin .and .W64 (.reg .r12) (.load 0 40 8) &&
    writesWithin w1997.S0 [(0, 1312, 1320), (1, 0, 8)] && w1997.S0.regions == [5456, 8, 24, 280, 24] &&
    keeps w1997.S1 [.rax, .rbx, .rcx, .r8, .r10, .r11] && w1997.S1.reg .rdx == some (.load 0 1304 8) &&
    w1997.S1.reg .rsi == some (.load 0 1296 8) && w1997.S1.reg .rdi == some (.load 0 48 8) &&
    w1997.S1.reg .rbp == some (.ptr 0 376) && w1997.S1.reg .rsp == some (.ptr 0 32) &&
    w1997.S1.reg .r9 == some (.reg .r13) && w1997.S1.reg .r12 == some (.bin .and .W64 (.reg .r12) (.load 0 40 8)) &&
    w1997.S1.reg .r13 == some (.bin .add .W64 (.load 0 56 8) (.lit 1)) &&
    w1997.S1.reg .r14 == some (.load 0 112 8) && w1997.S1.reg .r15 == some (.load 0 136 8) &&
    loadSym w1997.S1.mem 0 1312 8 == .bin .add .W64 (.load 0 56 8) (.lit 1) &&
    loadSym w1997.S1.mem 1 0 8 == .bin .and .W64 (.reg .r12) (.load 0 40 8) &&
    writesWithin w1997.S1 [(0, 1312, 1320), (1, 0, 8)] && w1997.S1.regions == [5456, 8, 24, 280, 24] &&
    keeps w1997.S2 [.rax, .rbx, .rcx, .r8, .r10, .r11] && w1997.S2.reg .rdx == some (.load 0 1304 8) &&
    w1997.S2.reg .rsi == some (.load 0 1296 8) && w1997.S2.reg .rdi == some (.load 0 48 8) &&
    w1997.S2.reg .rbp == some (.ptr 0 376) && w1997.S2.reg .rsp == some (.ptr 0 32) &&
    w1997.S2.reg .r9 == some (.reg .r13) && w1997.S2.reg .r12 == some (.bin .and .W64 (.reg .r12) (.load 0 40 8)) &&
    w1997.S2.reg .r13 == some (.bin .add .W64 (.load 0 56 8) (.lit 1)) &&
    w1997.S2.reg .r14 == some (.load 0 112 8) && w1997.S2.reg .r15 == some (.load 0 136 8) &&
    loadSym w1997.S2.mem 0 1312 8 == .bin .add .W64 (.load 0 56 8) (.lit 1) &&
    loadSym w1997.S2.mem 1 0 8 == .bin .and .W64 (.reg .r12) (.load 0 40 8) &&
    writesWithin w1997.S2 [(0, 1312, 1320), (1, 0, 8)] && w1997.S2.regions == [5456, 8, 24, 280, 24] &&
    keeps w1997.S3 [.rcx, .r8, .r10, .r11] && w1997.S3.reg .rax == some (.un .popcnt .W64 (.load 2 16 8)) &&
    w1997.S3.reg .rbx == some (.load 2 16 8) && w1997.S3.reg .rdx == some (.load 0 1304 8) &&
    w1997.S3.reg .rsi == some (.load 0 1296 8) && w1997.S3.reg .rdi == some (.load 0 48 8) &&
    w1997.S3.reg .rbp == some (.ptr 0 376) && w1997.S3.reg .rsp == some (.ptr 0 32) &&
    w1997.S3.reg .r9 == some (.reg .r13) && w1997.S3.reg .r12 == some (.bin .and .W64 (.reg .r12) (.load 0 40 8)) &&
    w1997.S3.reg .r13 == some (.bin .add .W64 (.load 0 56 8) (.lit 1)) &&
    w1997.S3.reg .r14 == some (.load 0 112 8) && w1997.S3.reg .r15 == some (.load 0 136 8) &&
    loadSym w1997.S3.mem 0 1312 8 == .bin .add .W64 (.load 0 56 8) (.lit 1) &&
    loadSym w1997.S3.mem 1 0 8 == .bin .and .W64 (.reg .r12) (.load 0 40 8) &&
    writesWithin w1997.S3 [(0, 1312, 1320), (1, 0, 8)] && w1997.S3.regions == [5456, 8, 24, 280, 24] &&
    keeps w1997.S4 [.rcx, .r8, .r10, .r11] && w1997.S4.reg .rax == some (.lit 164703072086692425) &&
    w1997.S4.reg .rbx == some (.load 2 16 8) && w1997.S4.reg .rdx == some (.load 0 1304 8) &&
    w1997.S4.reg .rsi == some (.load 0 1296 8) && w1997.S4.reg .rdi == some (.load 0 48 8) &&
    w1997.S4.reg .rbp == some (.ptr 0 376) && w1997.S4.reg .rsp == some (.ptr 0 32) &&
    w1997.S4.reg .r9 == some (.reg .r13) && w1997.S4.reg .r12 == some (.bin .and .W64 (.reg .r12) (.load 0 40 8)) &&
    w1997.S4.reg .r13 == some (.bin .add .W64 (.load 0 56 8) (.lit 1)) &&
    w1997.S4.reg .r14 == some (.load 0 112 8) && w1997.S4.reg .r15 == some (.load 0 136 8) &&
    loadSym w1997.S4.mem 0 1312 8 == .bin .add .W64 (.load 0 56 8) (.lit 1) &&
    loadSym w1997.S4.mem 1 0 8 == .bin .and .W64 (.reg .r12) (.load 0 40 8) &&
    writesWithin w1997.S4 [(0, 1312, 1320), (1, 0, 8)] && w1997.S4.regions == [5456, 8, 24, 280, 24] &&
    keeps w1997.S5 [.r10, .r11] && w1997.S5.reg .rax == some (.load 0 120 8) &&
    w1997.S5.reg .rbx == some (.ptr 0 1296) && w1997.S5.reg .rcx == some (.ptr 0 336) &&
    w1997.S5.reg .rdx == some (.ptr 0 224) && w1997.S5.reg .rsi == some (.load 0 136 8) &&
    w1997.S5.reg .rdi == some (.ptr 0 1296) && w1997.S5.reg .rbp == some (.ptr 0 376) &&
    w1997.S5.reg .rsp == some (.ptr 0 8) && w1997.S5.reg .r8 == some (.lit 1) && w1997.S5.reg .r9 == some (.lit 1) &&
    w1997.S5.reg .r12 == some (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) &&
    w1997.S5.reg .r13 == some (.bin .add .W64 (.load 0 56 8) (.lit 1)) &&
    w1997.S5.reg .r14 == some (.load 0 136 8) && w1997.S5.reg .r15 == some (.load 0 160 8) &&
    loadSym w1997.S5.mem 0 8 8 == .retAddr && loadSym w1997.S5.mem 0 16 8 == .lit 0 &&
    loadSym w1997.S5.mem 0 352 8 == .load 0 120 8 && loadSym w1997.S5.mem 0 344 8 == .load 0 96 8 &&
    loadSym w1997.S5.mem 0 336 8 == .load 0 80 8 &&
loadSym w1997.S5.mem 0 240 8 == .ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8))
      (.load 0 88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8) &&
    loadSym w1997.S5.mem 0 232 8 == .load 0 72 8 && loadSym w1997.S5.mem 0 224 8 == .load 0 104 8 &&
    loadSym w1997.S5.mem 3 272 8 == .bin .add .W64 (.load 3 272 8) (.lit 1) &&
    loadSym w1997.S5.mem 4 8 8 == .lit 8 && loadSym w1997.S5.mem 4 0 8 == .lit 0 &&
    loadSym w1997.S5.mem 4 16 8 == .lit 0 && loadSym w1997.S5.mem 0 1312 8 == .lit 0 &&
    loadSym w1997.S5.mem 0 1304 8 == .lit 8 && loadSym w1997.S5.mem 0 1296 8 == .lit 0 &&
    loadSym w1997.S5.mem 0 608 8 == .lit 0 && loadSym w1997.S5.mem 0 600 8 == .lit 8 &&
    loadSym w1997.S5.mem 0 592 8 == .lit 0 && loadSym w1997.S5.mem 0 40 8 == .load 0 1296 8 &&
    loadSym w1997.S5.mem 0 56 8 == .load 0 1304 8 &&
    loadSym w1997.S5.mem 1 0 8 == .bin .and .W64 (.reg .r12) (.load 0 40 8) &&
writesWithin w1997.S5 [(0, 8, 24), (0, 40, 48), (0, 56, 64), (0, 224, 248), (0, 336, 360), (0, 592, 616), (0, 1296,
      1320), (1, 0, 8), (3, 272, 280), (4, 0, 24)] && w1997.S5.regions == [5456, 8, 24, 280, 24] &&
    keeps w1997.S6 [.r8, .r10, .r11] && w1997.S6.reg .rax == some (.lit 9223372036854775808) &&
    w1997.S6.reg .rbx == some (.bin .add .W64 (.load 3 272 8) (.lit 1)) &&
w1997.S6.reg .rcx == some (.ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0
      88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8)) &&
    w1997.S6.reg .rdx == some (.lit 0) && w1997.S6.reg .rsi == some (.load 0 96 8) &&
    w1997.S6.reg .rdi == some (.load 0 136 8) && w1997.S6.reg .rbp == some (.ptr 0 376) &&
    w1997.S6.reg .rsp == some (.ptr 0 24) && w1997.S6.reg .r9 == some (.reg .r13) &&
    w1997.S6.reg .r12 == some (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) &&
    w1997.S6.reg .r13 == some (.bin .add .W64 (.load 0 56 8) (.lit 1)) &&
    w1997.S6.reg .r14 == some (.load 0 136 8) && w1997.S6.reg .r15 == some (.load 0 160 8) &&
    loadSym w1997.S6.mem 0 24 8 == .retAddr &&
loadSym w1997.S6.mem 0 88 8 == .ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load
      0 88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8) &&
    loadSym w1997.S6.mem 3 272 8 == .bin .add .W64 (.load 3 272 8) (.lit 1) &&
    loadSym w1997.S6.mem 4 8 8 == .lit 8 && loadSym w1997.S6.mem 4 0 8 == .lit 0 &&
    loadSym w1997.S6.mem 4 16 8 == .lit 0 && loadSym w1997.S6.mem 0 1312 8 == .lit 0 &&
    loadSym w1997.S6.mem 0 1304 8 == .lit 8 && loadSym w1997.S6.mem 0 1296 8 == .lit 0 &&
    loadSym w1997.S6.mem 0 608 8 == .lit 0 && loadSym w1997.S6.mem 0 600 8 == .lit 8 &&
    loadSym w1997.S6.mem 0 592 8 == .lit 0 && loadSym w1997.S6.mem 0 40 8 == .load 0 1296 8 &&
    loadSym w1997.S6.mem 0 56 8 == .load 0 1304 8 &&
    loadSym w1997.S6.mem 1 0 8 == .bin .and .W64 (.reg .r12) (.load 0 40 8) &&
writesWithin w1997.S6 [(0, 24, 32), (0, 40, 48), (0, 56, 64), (0, 88, 96), (0, 592, 616), (0, 1296, 1320), (1, 0, 8),
      (3, 272, 280), (4, 0, 24)] && w1997.S6.regions == [5456, 8, 24, 280, 24] && keeps w1997.S7 [.r8, .r10, .r11] &&
    w1997.S7.reg .rax == some (.lit 0) && w1997.S7.reg .rbx == some (.load 3 272 8) &&
    w1997.S7.reg .rcx == some (.lit 0) && w1997.S7.reg .rdx == some (.load 0 1304 8) &&
    w1997.S7.reg .rsi == some (.load 0 1296 8) && w1997.S7.reg .rdi == some (.load 0 208 8) &&
    w1997.S7.reg .rbp == some (.ptr 0 376) && w1997.S7.reg .rsp == some (.ptr 0 24) &&
    w1997.S7.reg .r9 == some (.reg .r13) && w1997.S7.reg .r12 == some (.load 0 712 8) &&
    w1997.S7.reg .r13 == some (.bin .add .W64 (.load 0 56 8) (.lit 1)) &&
    w1997.S7.reg .r14 == some (.load 0 136 8) && w1997.S7.reg .r15 == some (.load 0 136 8) &&
    loadSym w1997.S7.mem 0 24 8 == .retAddr && loadSym w1997.S7.mem 0 1312 8 == .lit 0 &&
    loadSym w1997.S7.mem 0 1304 8 == .lit 8 && loadSym w1997.S7.mem 0 1296 8 == .lit 0 &&
    loadSym w1997.S7.mem 0 608 8 == .lit 0 && loadSym w1997.S7.mem 0 600 8 == .lit 8 &&
    loadSym w1997.S7.mem 0 592 8 == .lit 0 && loadSym w1997.S7.mem 0 40 8 == .load 0 1296 8 &&
    loadSym w1997.S7.mem 0 56 8 == .load 0 1304 8 &&
    loadSym w1997.S7.mem 1 0 8 == .bin .and .W64 (.reg .r12) (.load 0 40 8) &&
    writesWithin w1997.S7 [(0, 24, 32), (0, 40, 48), (0, 56, 64), (0, 592, 616), (0, 1296, 1320), (1, 0, 8)] &&
    w1997.S7.regions == [5456, 8, 24, 280, 24] && keeps w1997.S8 [.r10, .r11] &&
    w1997.S8.reg .rax == some (.lit 0) &&
    w1997.S8.reg .rbx == some (.bin .sub .W64 (.load 0 712 8) (.load 0 704 8)) &&
    w1997.S8.reg .rdx == some (.load 0 1304 8) && w1997.S8.reg .rsi == some (.load 0 672 8) &&
    w1997.S8.reg .rdi == some (.bin .mul .W64 (.bin .sub .W64 (.load 0 712 8) (.load 0 704 8)) (.lit 8)) &&
    w1997.S8.reg .rbp == some (.ptr 0 376) && w1997.S8.reg .rsp == some (.ptr 0 32) &&
    w1997.S8.reg .r8 == some (.load 0 696 8) && w1997.S8.reg .r9 == some (.reg .r13) &&
    w1997.S8.reg .r12 == some (.load 0 712 8) &&
    w1997.S8.reg .r13 == some (.bin .add .W64 (.load 0 56 8) (.lit 1)) &&
    w1997.S8.reg .r14 == some (.un .tzcnt .W64 (.load 2 16 8)) && w1997.S8.reg .r15 == some (.load 0 704 8) &&
    loadSym w1997.S8.mem 0 936 8 == .bin .add .W64 (.lit 16) (.load 0 688 8) &&
    loadSym w1997.S8.mem 0 112 8 == .load 0 712 8 && loadSym w1997.S8.mem 0 944 8 == .load 0 664 8 &&
    loadSym w1997.S8.mem 0 952 8 == .bin .shl .W32 (.un .trunc .W32 (.un .tzcnt .W64 (.load 2 16 8))) (.lit 5) &&
    loadSym w1997.S8.mem 0 184 8 == .lit 8 && loadSym w1997.S8.mem 0 608 8 == .lit 0 &&
    loadSym w1997.S8.mem 0 600 8 == .lit 8 && loadSym w1997.S8.mem 0 592 8 == .lit 0 &&
    loadSym w1997.S8.mem 0 40 8 == .load 0 1296 8 && loadSym w1997.S8.mem 0 56 8 == .load 0 1304 8 &&
    loadSym w1997.S8.mem 0 1312 8 == .bin .add .W64 (.load 0 56 8) (.lit 1) &&
    loadSym w1997.S8.mem 1 0 8 == .bin .and .W64 (.reg .r12) (.load 0 40 8) &&
writesWithin w1997.S8 [(0, 40, 48), (0, 56, 64), (0, 112, 120), (0, 184, 193), (0, 592, 616), (0, 936, 960), (0, 1312,
      1320), (1, 0, 8)] && w1997.S8.regions == [5456, 8, 24, 280, 24] && keeps w1997.S9 [.rcx, .r8, .r10, .r11] &&
    w1997.S9.reg .rax == some (.lit 164703072086692425) && w1997.S9.reg .rbx == some (.load 2 16 8) &&
    w1997.S9.reg .rdx == some (.load 0 1304 8) && w1997.S9.reg .rsi == some (.lit 8) &&
    w1997.S9.reg .rdi == some (.bin .mul .W64 (.bin .add .W64 (.load 0 56 8) (.lit 1)) (.lit 56)) &&
    w1997.S9.reg .rbp == some (.ptr 0 376) && w1997.S9.reg .rsp == some (.ptr 0 24) &&
    w1997.S9.reg .r9 == some (.reg .r13) && w1997.S9.reg .r12 == some (.load 0 712 8) &&
    w1997.S9.reg .r13 == some (.bin .add .W64 (.load 0 56 8) (.lit 1)) &&
    w1997.S9.reg .r14 == some (.load 0 112 8) && w1997.S9.reg .r15 == some (.load 0 136 8) &&
    loadSym w1997.S9.mem 0 24 8 == .retAddr && loadSym w1997.S9.mem 0 40 8 == .load 0 1296 8 &&
    loadSym w1997.S9.mem 0 56 8 == .load 0 1304 8 &&
    loadSym w1997.S9.mem 0 1312 8 == .bin .add .W64 (.load 0 56 8) (.lit 1) &&
    loadSym w1997.S9.mem 1 0 8 == .bin .and .W64 (.reg .r12) (.load 0 40 8) &&
    writesWithin w1997.S9 [(0, 24, 32), (0, 40, 48), (0, 56, 64), (0, 1312, 1320), (1, 0, 8)] &&
    w1997.S9.regions == [5456, 8, 24, 280, 24]) = true := by
  decide +kernel

theorem w2045_ok : (keeps w2045.S0 [.rax, .rbx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2045.S0.reg .rcx == some (.reg .r13) && w2045.S0.reg .rdx == some (.load 0 56 8) &&
    w2045.S0.reg .rbp == some (.ptr 0 376) && w2045.S0.reg .rsp == some (.ptr 0 32) && w2045.S0.mem == [] &&
    w2045.S0.regions == [5456, 280, 24] && keeps w2045.S1 [.r10, .r11, .r13] &&
    w2045.S1.reg .rax == some (.load 0 120 8) && w2045.S1.reg .rbx == some (.ptr 0 1296) &&
    w2045.S1.reg .rcx == some (.ptr 0 336) && w2045.S1.reg .rdx == some (.ptr 0 224) &&
    w2045.S1.reg .rsi == some (.load 0 136 8) && w2045.S1.reg .rdi == some (.ptr 0 1296) &&
    w2045.S1.reg .rbp == some (.ptr 0 376) && w2045.S1.reg .rsp == some (.ptr 0 8) &&
    w2045.S1.reg .r8 == some (.lit 1) && w2045.S1.reg .r9 == some (.lit 1) &&
    w2045.S1.reg .r12 == some (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) &&
    w2045.S1.reg .r14 == some (.load 0 136 8) && w2045.S1.reg .r15 == some (.load 0 160 8) &&
    loadSym w2045.S1.mem 0 8 8 == .retAddr && loadSym w2045.S1.mem 0 16 8 == .lit 0 &&
    loadSym w2045.S1.mem 0 352 8 == .load 0 120 8 && loadSym w2045.S1.mem 0 344 8 == .load 0 96 8 &&
    loadSym w2045.S1.mem 0 336 8 == .load 0 80 8 &&
loadSym w2045.S1.mem 0 240 8 == .ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8))
      (.load 0 88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8) &&
    loadSym w2045.S1.mem 0 232 8 == .load 0 72 8 && loadSym w2045.S1.mem 0 224 8 == .load 0 104 8 &&
    loadSym w2045.S1.mem 1 272 8 == .bin .add .W64 (.load 1 272 8) (.lit 1) &&
    loadSym w2045.S1.mem 2 8 8 == .reg .rax && loadSym w2045.S1.mem 2 0 8 == .reg .r13 &&
    loadSym w2045.S1.mem 2 16 8 == .lit 0 && loadSym w2045.S1.mem 0 1312 8 == .lit 0 &&
    loadSym w2045.S1.mem 0 1304 8 == .reg .rax && loadSym w2045.S1.mem 0 1296 8 == .reg .r13 &&
    loadSym w2045.S1.mem 0 608 8 == .lit 0 && loadSym w2045.S1.mem 0 600 8 == .reg .rax &&
    loadSym w2045.S1.mem 0 592 8 == .reg .r13 &&
writesWithin w2045.S1 [(0, 8, 24), (0, 224, 248), (0, 336, 360), (0, 592, 616), (0, 1296, 1320), (1, 272, 280), (2, 0,
      24)] && w2045.S1.regions == [5456, 280, 24] && keeps w2045.S2 [.r8, .r9, .r10, .r11, .r13] &&
    w2045.S2.reg .rax == some (.lit 9223372036854775808) &&
    w2045.S2.reg .rbx == some (.bin .add .W64 (.load 1 272 8) (.lit 1)) &&
w2045.S2.reg .rcx == some (.ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0
      88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8)) &&
    w2045.S2.reg .rdx == some (.lit 0) && w2045.S2.reg .rsi == some (.load 0 96 8) &&
    w2045.S2.reg .rdi == some (.load 0 136 8) && w2045.S2.reg .rbp == some (.ptr 0 376) &&
    w2045.S2.reg .rsp == some (.ptr 0 24) &&
    w2045.S2.reg .r12 == some (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) &&
    w2045.S2.reg .r14 == some (.load 0 136 8) && w2045.S2.reg .r15 == some (.load 0 160 8) &&
    loadSym w2045.S2.mem 0 24 8 == .retAddr &&
loadSym w2045.S2.mem 0 88 8 == .ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load
      0 88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8) &&
    loadSym w2045.S2.mem 1 272 8 == .bin .add .W64 (.load 1 272 8) (.lit 1) &&
    loadSym w2045.S2.mem 2 8 8 == .reg .rax && loadSym w2045.S2.mem 2 0 8 == .reg .r13 &&
    loadSym w2045.S2.mem 2 16 8 == .lit 0 && loadSym w2045.S2.mem 0 1312 8 == .lit 0 &&
    loadSym w2045.S2.mem 0 1304 8 == .reg .rax && loadSym w2045.S2.mem 0 1296 8 == .reg .r13 &&
    loadSym w2045.S2.mem 0 608 8 == .lit 0 && loadSym w2045.S2.mem 0 600 8 == .reg .rax &&
    loadSym w2045.S2.mem 0 592 8 == .reg .r13 &&
    writesWithin w2045.S2 [(0, 24, 32), (0, 88, 96), (0, 592, 616), (0, 1296, 1320), (1, 272, 280), (2, 0, 24)] &&
    w2045.S2.regions == [5456, 280, 24] && keeps w2045.S3 [.rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w2045.S3.reg .rax == some (.lit 0) && w2045.S3.reg .rbx == some (.load 1 272 8) &&
    w2045.S3.reg .rcx == some (.reg .r13) && w2045.S3.reg .rdx == some (.load 0 56 8) &&
    w2045.S3.reg .rdi == some (.load 0 208 8) && w2045.S3.reg .rbp == some (.ptr 0 376) &&
    w2045.S3.reg .rsp == some (.ptr 0 24) && w2045.S3.reg .r14 == some (.load 0 136 8) &&
    loadSym w2045.S3.mem 0 24 8 == .retAddr && loadSym w2045.S3.mem 0 1312 8 == .lit 0 &&
    loadSym w2045.S3.mem 0 1304 8 == .reg .rax && loadSym w2045.S3.mem 0 1296 8 == .reg .r13 &&
    loadSym w2045.S3.mem 0 608 8 == .lit 0 && loadSym w2045.S3.mem 0 600 8 == .reg .rax &&
    loadSym w2045.S3.mem 0 592 8 == .reg .r13 &&
    writesWithin w2045.S3 [(0, 24, 32), (0, 592, 616), (0, 1296, 1320)] && w2045.S3.regions == [5456, 280, 24] &&
    keeps w2045.S4 [.r9, .r10, .r11, .r12, .r13] && w2045.S4.reg .rax == some (.lit 0) &&
    w2045.S4.reg .rbx == some (.bin .sub .W64 (.reg .r12) (.load 0 704 8)) &&
    w2045.S4.reg .rdx == some (.load 0 56 8) && w2045.S4.reg .rsi == some (.load 0 672 8) &&
    w2045.S4.reg .rdi == some (.bin .mul .W64 (.bin .sub .W64 (.reg .r12) (.load 0 704 8)) (.lit 8)) &&
    w2045.S4.reg .rbp == some (.ptr 0 376) && w2045.S4.reg .rsp == some (.ptr 0 32) &&
    w2045.S4.reg .r8 == some (.load 0 696 8) && w2045.S4.reg .r14 == some (.un .tzcnt .W64 (.reg .rbx)) &&
    w2045.S4.reg .r15 == some (.load 0 704 8) &&
    loadSym w2045.S4.mem 0 936 8 == .bin .add .W64 (.lit 16) (.load 0 688 8) &&
    loadSym w2045.S4.mem 0 112 8 == .reg .r12 && loadSym w2045.S4.mem 0 944 8 == .load 0 664 8 &&
    loadSym w2045.S4.mem 0 952 8 == .bin .shl .W32 (.un .trunc .W32 (.un .tzcnt .W64 (.reg .rbx))) (.lit 5) &&
    loadSym w2045.S4.mem 0 184 8 == .reg .rax && loadSym w2045.S4.mem 0 608 8 == .lit 0 &&
    loadSym w2045.S4.mem 0 600 8 == .reg .rax && loadSym w2045.S4.mem 0 592 8 == .reg .r13 &&
    writesWithin w2045.S4 [(0, 112, 120), (0, 184, 193), (0, 592, 616), (0, 936, 960)] &&
    w2045.S4.regions == [5456, 280, 24]) = true := by
  decide +kernel

theorem w2086_ok : (keeps w2086.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w2086.S0.reg .rax == some (.bin .sub .W64 (.reg .rsi) (.bin .mul .W64 (.reg .r15) (.load 1 0 8))) &&
    w2086.S0.reg .rbp == some (.bin .mul .W64 (.reg .r15) (.load 1 0 8)) && w2086.S0.reg .rsp == some (.ptr 0 32) &&
    w2086.S0.reg .r12 == some (.load 1 0 8) && loadSym w2086.S0.mem 0 48 8 == .reg .rax &&
    writesWithin w2086.S0 [(0, 48, 56)] && w2086.S0.regions == [5456, 8] &&
    keeps w2086.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w2086.S1.reg .rax == some (.bin .sub .W64 (.reg .rsi) (.bin .mul .W64 (.reg .r15) (.load 1 0 8))) &&
    w2086.S1.reg .rbp == some (.bin .mul .W64 (.reg .r15) (.load 1 0 8)) && w2086.S1.reg .rsp == some (.ptr 0 32) &&
    w2086.S1.reg .r12 == some (.load 1 0 8) && loadSym w2086.S1.mem 0 48 8 == .reg .rax &&
    writesWithin w2086.S1 [(0, 48, 56)] && w2086.S1.regions == [5456, 8] &&
    keeps w2086.S2 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w2086.S2.reg .rax == some (.bin .sub .W64 (.reg .rsi) (.bin .mul .W64 (.reg .r15) (.load 1 0 8))) &&
    w2086.S2.reg .rbp == some (.bin .mul .W64 (.reg .r15) (.load 1 0 8)) && w2086.S2.reg .rsp == some (.ptr 0 32) &&
    w2086.S2.reg .r12 == some (.load 1 0 8) && loadSym w2086.S2.mem 0 48 8 == .reg .rax &&
    writesWithin w2086.S2 [(0, 48, 56)] && w2086.S2.regions == [5456, 8] &&
    keeps w2086.S3 [.rbx, .rdx, .r8, .r9, .r10, .r11, .r13, .r14, .r15] && w2086.S3.reg .rax == some (.lit 8) &&
    w2086.S3.reg .rcx == some (.lit 0) && w2086.S3.reg .rsi == some (.reg .r15) &&
    w2086.S3.reg .rdi == some (.ptr 0 224) && w2086.S3.reg .rbp == some (.bin .mul .W64 (.reg .r15) (.load 1 0 8)) &&
    w2086.S3.reg .rsp == some (.ptr 0 24) && w2086.S3.reg .r12 == some (.load 1 0 8) &&
    loadSym w2086.S3.mem 0 24 8 == .retAddr && loadSym w2086.S3.mem 0 232 8 == .lit 8 &&
    loadSym w2086.S3.mem 0 224 8 == .lit 0 && loadSym w2086.S3.mem 0 240 8 == .lit 0 &&
    loadSym w2086.S3.mem 0 352 8 == .lit 0 && loadSym w2086.S3.mem 0 344 8 == .lit 8 &&
    loadSym w2086.S3.mem 0 336 8 == .lit 0 && loadSym w2086.S3.mem 0 304 8 == .reg .r8 &&
    loadSym w2086.S3.mem 0 960 8 == .reg .rsi && loadSym w2086.S3.mem 0 48 8 == .reg .rax &&
    writesWithin w2086.S3 [(0, 24, 32), (0, 48, 56), (0, 224, 248), (0, 304, 312), (0, 336, 360), (0, 960, 968)] &&
    w2086.S3.regions == [5456, 8] && keeps w2086.S4 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w2086.S4.reg .rax == some (.lit 8) && w2086.S4.reg .rcx == some (.lit 0) &&
    w2086.S4.reg .rdi == some (.bin .mul .W64 (.reg .rbx) (.lit 8)) &&
    w2086.S4.reg .rbp == some (.bin .mul .W64 (.reg .r15) (.load 1 0 8)) && w2086.S4.reg .rsp == some (.ptr 0 32) &&
    w2086.S4.reg .r12 == some (.load 1 0 8) && loadSym w2086.S4.mem 0 352 8 == .lit 0 &&
    loadSym w2086.S4.mem 0 344 8 == .lit 8 && loadSym w2086.S4.mem 0 336 8 == .lit 0 &&
    loadSym w2086.S4.mem 0 304 8 == .reg .r8 && loadSym w2086.S4.mem 0 960 8 == .reg .rsi &&
    loadSym w2086.S4.mem 0 48 8 == .reg .rax &&
    writesWithin w2086.S4 [(0, 48, 56), (0, 304, 312), (0, 336, 360), (0, 960, 968)] &&
    w2086.S4.regions == [5456, 8] && keeps w2086.S5 [.rbx, .rcx, .rdx, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w2086.S5.reg .rax == some (.bin .sub .W64 (.reg .rsi) (.bin .mul .W64 (.reg .r15) (.load 1 0 8))) &&
    w2086.S5.reg .rsi == some (.lit 8) && w2086.S5.reg .rdi == some (.bin .mul .W64 (.reg .rbx) (.lit 8)) &&
    w2086.S5.reg .rbp == some (.bin .mul .W64 (.reg .r15) (.load 1 0 8)) && w2086.S5.reg .rsp == some (.ptr 0 24) &&
    w2086.S5.reg .r12 == some (.load 1 0 8) && loadSym w2086.S5.mem 0 24 8 == .retAddr &&
    loadSym w2086.S5.mem 0 304 8 == .reg .r8 && loadSym w2086.S5.mem 0 960 8 == .reg .rsi &&
    loadSym w2086.S5.mem 0 48 8 == .reg .rax &&
    writesWithin w2086.S5 [(0, 24, 32), (0, 48, 56), (0, 304, 312), (0, 960, 968)] &&
    w2086.S5.regions == [5456, 8]) = true := by
  decide +kernel

theorem w2106_ok : (csOk w2106.S0 && keeps w2106.S0 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w2106.S0.reg .rcx == some (.reg .rbx) && w2106.S0.reg .rsp == some (.ptr 0 32) && w2106.S0.mem == [] &&
    w2106.S0.regions == [5456] && csOk w2106.S1 && keeps w2106.S1 [.rax, .rdx, .r8, .r9, .r10, .r11] &&
    w2106.S1.reg .rcx == some (.reg .rbx) && w2106.S1.reg .rsi == some (.reg .r15) &&
    w2106.S1.reg .rdi == some (.ptr 0 224) && w2106.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w2106.S1.mem 0 24 8 == .retAddr && loadSym w2106.S1.mem 0 232 8 == .reg .rax &&
    loadSym w2106.S1.mem 0 224 8 == .reg .rbx && loadSym w2106.S1.mem 0 240 8 == .lit 0 &&
    loadSym w2106.S1.mem 0 352 8 == .lit 0 && loadSym w2106.S1.mem 0 344 8 == .reg .rax &&
    loadSym w2106.S1.mem 0 336 8 == .reg .rbx && writesWithin w2106.S1 [(0, 24, 32), (0, 224, 248), (0, 336, 360)] &&
    w2106.S1.regions == [5456] && csOk w2106.S2 && keeps w2106.S2 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w2106.S2.reg .rcx == some (.lit 0) && w2106.S2.reg .rsp == some (.ptr 0 32) &&
    loadSym w2106.S2.mem 0 352 8 == .lit 0 && loadSym w2106.S2.mem 0 344 8 == .reg .rax &&
    loadSym w2106.S2.mem 0 336 8 == .reg .rbx && writesWithin w2106.S2 [(0, 336, 360)] &&
    w2106.S2.regions == [5456]) = true := by
  decide +kernel

theorem w2120_ok : (csOk w2120.S0 && keeps w2120.S0 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w2120.S0.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && w2120.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w2120.S0.mem 1 0 8 == .lit 0 && writesWithin w2120.S0 [(1, 0, 8)] && w2120.S0.regions == [5456, 8] &&
    csOk w2120.S1 && keeps w2120.S1 [.rdx, .r8, .r9, .r10, .r11] && w2120.S1.reg .rax == some (.load 0 344 8) &&
    w2120.S1.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && w2120.S1.reg .rsi == some (.reg .r15) &&
    w2120.S1.reg .rdi == some (.ptr 0 224) && w2120.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w2120.S1.mem 0 24 8 == .retAddr && loadSym w2120.S1.mem 0 232 8 == .load 0 344 8 &&
    loadSym w2120.S1.mem 0 224 8 == .load 0 336 8 && loadSym w2120.S1.mem 0 240 8 == .reg .rbx &&
    loadSym w2120.S1.mem 0 352 8 == .reg .rbx && loadSym w2120.S1.mem 1 0 8 == .lit 0 &&
    writesWithin w2120.S1 [(0, 24, 32), (0, 224, 248), (0, 352, 360), (1, 0, 8)] &&
    w2120.S1.regions == [5456, 8]) = true := by
  decide +kernel

end

end X86.Pilot.StackOpenWalksW12
