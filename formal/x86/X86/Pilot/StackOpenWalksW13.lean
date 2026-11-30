module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym

/-!
# `stack_open::open`: the walks from directives 2137 to 2273

From `scripts/walkgen.py Stack_open_open` (its draft's walks starting in this range, the cuts of the whole function).
Region 0 is the stack, 5456 bytes up to the return address's end (the body's RSP, `B m`, at 32), each walk's decided
check (`wI_ok`) its leaves' registers, writes and regions.
-/

namespace X86.Pilot.StackOpenWalksW13

open X86.Sym X86.Code.F.Stack_open_open

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w2137` from directive 2137, `movq 208(%rsp), %rax`; regions 1 at `.bin .add .W64 (.load 0 184 8) (.bin
.mul .W64 (.load 0 48 8) (.lit 56))`, 2 at `.load 0 136 8`, 3 at `.bin .add .W64 (.load 2 264 8) (.bin .mul
.W64 (.bin .add .W64 (.load 2 272 8) (.bin .mul .W64 (.load 2 272 8) (.lit 2))) (.lit 8))`. -/
def S2137 : SState := ((((init [5456, 56, 280, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64
    (.load 0 184 8) (.bin .mul .W64 (.load 0 48 8) (.lit 56))) 1 0).withAlias (.load 0 136 8) 2 0).withAlias (.bin
    .add .W64 (.load 2 264 8) (.bin .mul .W64 (.bin .add .W64 (.load 2 272 8) (.bin .mul .W64 (.load 2 272 8) (.lit
    2))) (.lit 8))) 3 0
/-- Walk `w2145` from directive 2145, `.LStack_open_open_270:`; regions 1 at `.bin .add .W64 (.reg .rcx) (.bin
.mul .W64 (.reg .rdx) (.lit 8))`, 2 at `.bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rdx) (.lit 8))`, 3
at `.bin .add .W64 (.load 0 184 8) (.bin .mul .W64 (.load 0 48 8) (.lit 56))`, 4 at `.load 0 136 8`, 5 at
`.bin .add .W64 (.load 4 264 8) (.bin .mul .W64 (.bin .add .W64 (.load 4 272 8) (.bin .mul .W64 (.load 4 272
8) (.lit 2))) (.lit 8))`. -/
def S2145 : SState := ((((((init [5456, 8, 8, 56, 280, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rdx) (.lit 8))) 1 0).withAlias (.bin .add .W64 (.reg .rsi) (.bin .mul .W64
    (.reg .rdx) (.lit 8))) 2 0).withAlias (.bin .add .W64 (.load 0 184 8) (.bin .mul .W64 (.load 0 48 8) (.lit 56))) 3
    0).withAlias (.load 0 136 8) 4 0).withAlias (.bin .add .W64 (.load 4 264 8) (.bin .mul .W64 (.bin .add .W64 (.load
    4 272 8) (.bin .mul .W64 (.load 4 272 8) (.lit 2))) (.lit 8))) 5 0
/-- Walk `w2163` from directive 2163, `testq %rax, %rax`. -/
def S2163 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w2171` from directive 2171, `.LStack_open_open_276:`; regions 1 at `.reg .rcx` -8, 2 at `.bin .add .W64
(.load 1 0 8) (.bin .shl .W64 (.bin .xor .W64 (.bin .shr .W64 (.reg .r12) (.reg .rdx)) (.lit 1)) (.lit 5))`, 3
at `.reg .rax`, 4 at `.bin .add .W64 (.load 0 184 8) (.bin .mul .W64 (.load 0 48 8) (.lit 56))`, 5 at `.load 0
136 8`, 6 at `.bin .add .W64 (.load 5 264 8) (.bin .mul .W64 (.bin .add .W64 (.load 5 272 8) (.bin .mul .W64
(.load 5 272 8) (.lit 2))) (.lit 8))`. -/
def S2171 : SState := (((((((init [5456, 16, 32, 32, 56, 280, 24] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0
    4).withAlias (.reg .rcx) 1 8).withAlias (.bin .add .W64 (.load 1 0 8) (.bin .shl .W64 (.bin .xor .W64 (.bin .shr
    .W64 (.reg .r12) (.reg .rdx)) (.lit 1)) (.lit 5))) 2 0).withAlias (.reg .rax) 3 0).withAlias (.bin .add .W64
    (.load 0 184 8) (.bin .mul .W64 (.load 0 48 8) (.lit 56))) 4 0).withAlias (.load 0 136 8) 5 0).withAlias (.bin
    .add .W64 (.load 5 264 8) (.bin .mul .W64 (.bin .add .W64 (.load 5 272 8) (.bin .mul .W64 (.load 5 272 8) (.lit
    2))) (.lit 8))) 6 0
/-- Walk `w2233` from directive 2233, `.LStack_open_open_283:`; regions 1 at `.reg .r14`, 2 at `.bin .add .W64
(.load 1 264 8) (.bin .mul .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) (.lit 8))`. -/
def S2233 : SState := (((init [5456, 280, 24] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4).withAlias (.reg
    .r14) 1 0).withAlias (.bin .add .W64 (.load 1 264 8) (.bin .mul .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64
    (.reg .rbx) (.lit 2))) (.lit 8))) 2 0
/-- Walk `w2257` from directive 2257, `movq %rax, %rbx`. -/
def S2257 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w2261` from directive 2261, `movq %r15, 624(%rsp)`. -/
def S2261 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w2273` from directive 2273, `movq 208(%rsp), %rax`. -/
def S2273 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4

sym_walk w2137 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2137 S2137
sym_walk w2145 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2145 S2145
sym_walk w2163 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2163 S2163
sym_walk w2171 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2171 S2171
sym_walk w2233 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2233 S2233
sym_walk w2257 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2257 S2257
sym_walk w2261 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2261 S2261
sym_walk w2273 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2273 S2273

theorem w2137_ok : (keeps w2137.S0 [.rbx, .rdi, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2137.S0.reg .rax == some (.bin .add .W64 (.load 0 48 8) (.lit 1)) &&
    w2137.S0.reg .rcx == some (.bin .merge .W8 (.load 0 184 8) (.un .trunc .W8 (.load 0 192 1))) &&
    w2137.S0.reg .rdx == some (.load 0 56 8) && w2137.S0.reg .rsi == some (.load 0 960 8) &&
    w2137.S0.reg .rbp == some (.ptr 0 376) && w2137.S0.reg .rsp == some (.ptr 0 32) &&
    w2137.S0.reg .r8 == some (.load 0 304 8) && loadSym w2137.S0.mem 1 48 8 == .reg .r12 &&
    loadSym w2137.S0.mem 1 24 8 == .lit 0 && loadSym w2137.S0.mem 1 16 8 == .load 0 240 8 &&
    loadSym w2137.S0.mem 1 8 8 == .load 0 232 8 && loadSym w2137.S0.mem 1 0 8 == .load 0 224 8 &&
    loadSym w2137.S0.mem 1 40 8 == .lit 0 && loadSym w2137.S0.mem 1 32 8 == .lit 1 &&
    loadSym w2137.S0.mem 0 1328 8 == .lit 1 && loadSym w2137.S0.mem 0 1320 8 == .lit 0 &&
    loadSym w2137.S0.mem 0 1336 8 == .lit 0 && loadSym w2137.S0.mem 0 352 8 == .lit 0 &&
    loadSym w2137.S0.mem 0 344 8 == .lit 1 && loadSym w2137.S0.mem 0 336 8 == .lit 0 &&
    loadSym w2137.S0.mem 0 1312 8 == .load 0 240 8 && loadSym w2137.S0.mem 0 1304 8 == .load 0 232 8 &&
    loadSym w2137.S0.mem 0 1296 8 == .load 0 224 8 && loadSym w2137.S0.mem 0 240 8 == .load 0 240 8 &&
    writesWithin w2137.S0 [(0, 240, 248), (0, 336, 360), (0, 1296, 1344), (1, 0, 56)] &&
    w2137.S0.regions == [5456, 56, 280, 24] && keeps w2137.S1 [.r10, .r11, .r13] &&
    w2137.S1.reg .rax == some (.load 0 120 8) && w2137.S1.reg .rbx == some (.ptr 0 1296) &&
    w2137.S1.reg .rcx == some (.ptr 0 336) && w2137.S1.reg .rdx == some (.ptr 0 224) &&
    w2137.S1.reg .rsi == some (.load 0 136 8) && w2137.S1.reg .rdi == some (.ptr 0 1296) &&
    w2137.S1.reg .rbp == some (.ptr 0 376) && w2137.S1.reg .rsp == some (.ptr 0 8) &&
    w2137.S1.reg .r8 == some (.lit 1) && w2137.S1.reg .r9 == some (.lit 1) &&
    w2137.S1.reg .r12 == some (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) &&
    w2137.S1.reg .r14 == some (.load 0 136 8) && w2137.S1.reg .r15 == some (.load 0 160 8) &&
    loadSym w2137.S1.mem 0 8 8 == .retAddr && loadSym w2137.S1.mem 0 16 8 == .lit 0 &&
    loadSym w2137.S1.mem 0 352 8 == .load 0 120 8 && loadSym w2137.S1.mem 0 344 8 == .load 0 96 8 &&
    loadSym w2137.S1.mem 0 336 8 == .load 0 80 8 &&
loadSym w2137.S1.mem 0 240 8 == .ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8))
      (.load 0 88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8) &&
    loadSym w2137.S1.mem 0 232 8 == .load 0 72 8 && loadSym w2137.S1.mem 0 224 8 == .load 0 104 8 &&
    loadSym w2137.S1.mem 2 272 8 == .bin .add .W64 (.load 2 272 8) (.lit 1) &&
    loadSym w2137.S1.mem 3 8 8 == .load 0 600 8 && loadSym w2137.S1.mem 3 0 8 == .load 0 592 8 &&
    loadSym w2137.S1.mem 3 16 8 == .bin .add .W64 (.load 0 48 8) (.lit 1) &&
    loadSym w2137.S1.mem 0 1312 8 == .bin .add .W64 (.load 0 48 8) (.lit 1) &&
    loadSym w2137.S1.mem 0 1304 8 == .load 0 600 8 && loadSym w2137.S1.mem 0 1296 8 == .load 0 592 8 &&
    loadSym w2137.S1.mem 1 48 8 == .reg .r12 && loadSym w2137.S1.mem 1 24 8 == .lit 0 &&
    loadSym w2137.S1.mem 1 16 8 == .load 0 240 8 && loadSym w2137.S1.mem 1 8 8 == .load 0 232 8 &&
    loadSym w2137.S1.mem 1 0 8 == .load 0 224 8 && loadSym w2137.S1.mem 1 40 8 == .lit 0 &&
    loadSym w2137.S1.mem 1 32 8 == .lit 1 && loadSym w2137.S1.mem 0 1328 8 == .lit 1 &&
    loadSym w2137.S1.mem 0 1320 8 == .lit 0 && loadSym w2137.S1.mem 0 1336 8 == .lit 0 &&
writesWithin w2137.S1 [(0, 8, 24), (0, 224, 248), (0, 336, 360), (0, 1296, 1344), (1, 0, 56), (2, 272, 280), (3, 0,
      24)] && w2137.S1.regions == [5456, 56, 280, 24] && keeps w2137.S2 [.r9, .r10, .r11, .r13] &&
    w2137.S2.reg .rax == some (.lit 9223372036854775808) &&
    w2137.S2.reg .rbx == some (.bin .add .W64 (.load 2 272 8) (.lit 1)) &&
w2137.S2.reg .rcx == some (.ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0
      88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8)) &&
    w2137.S2.reg .rdx == some (.bin .add .W64 (.load 0 48 8) (.lit 1)) && w2137.S2.reg .rsi == some (.load 0 96 8) &&
    w2137.S2.reg .rdi == some (.load 0 136 8) && w2137.S2.reg .rbp == some (.ptr 0 376) &&
    w2137.S2.reg .rsp == some (.ptr 0 24) && w2137.S2.reg .r8 == some (.load 0 304 8) &&
    w2137.S2.reg .r12 == some (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) &&
    w2137.S2.reg .r14 == some (.load 0 136 8) && w2137.S2.reg .r15 == some (.load 0 160 8) &&
    loadSym w2137.S2.mem 0 24 8 == .retAddr &&
loadSym w2137.S2.mem 0 88 8 == .ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load
      0 88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8) &&
    loadSym w2137.S2.mem 2 272 8 == .bin .add .W64 (.load 2 272 8) (.lit 1) &&
    loadSym w2137.S2.mem 3 8 8 == .load 0 600 8 && loadSym w2137.S2.mem 3 0 8 == .load 0 592 8 &&
    loadSym w2137.S2.mem 3 16 8 == .bin .add .W64 (.load 0 48 8) (.lit 1) &&
    loadSym w2137.S2.mem 0 1312 8 == .bin .add .W64 (.load 0 48 8) (.lit 1) &&
    loadSym w2137.S2.mem 0 1304 8 == .load 0 600 8 && loadSym w2137.S2.mem 0 1296 8 == .load 0 592 8 &&
    loadSym w2137.S2.mem 1 48 8 == .reg .r12 && loadSym w2137.S2.mem 1 24 8 == .lit 0 &&
    loadSym w2137.S2.mem 1 16 8 == .load 0 240 8 && loadSym w2137.S2.mem 1 8 8 == .load 0 232 8 &&
    loadSym w2137.S2.mem 1 0 8 == .load 0 224 8 && loadSym w2137.S2.mem 1 40 8 == .lit 0 &&
    loadSym w2137.S2.mem 1 32 8 == .lit 1 && loadSym w2137.S2.mem 0 1328 8 == .lit 1 &&
    loadSym w2137.S2.mem 0 1320 8 == .lit 0 && loadSym w2137.S2.mem 0 1336 8 == .lit 0 &&
    loadSym w2137.S2.mem 0 352 8 == .lit 0 && loadSym w2137.S2.mem 0 344 8 == .lit 1 &&
    loadSym w2137.S2.mem 0 336 8 == .lit 0 && loadSym w2137.S2.mem 0 240 8 == .load 0 240 8 &&
writesWithin w2137.S2 [(0, 24, 32), (0, 88, 96), (0, 240, 248), (0, 336, 360), (0, 1296, 1344), (1, 0, 56), (2, 272,
      280), (3, 0, 24)] && w2137.S2.regions == [5456, 56, 280, 24] &&
    keeps w2137.S3 [.r9, .r10, .r11, .r12, .r13, .r15] &&
    w2137.S3.reg .rax == some (.bin .add .W64 (.load 0 48 8) (.lit 1)) &&
    w2137.S3.reg .rbx == some (.load 2 272 8) &&
    w2137.S3.reg .rcx == some (.bin .merge .W8 (.load 0 184 8) (.un .trunc .W8 (.load 0 192 1))) &&
    w2137.S3.reg .rdx == some (.load 0 56 8) && w2137.S3.reg .rsi == some (.load 0 960 8) &&
    w2137.S3.reg .rdi == some (.load 0 208 8) && w2137.S3.reg .rbp == some (.ptr 0 376) &&
    w2137.S3.reg .rsp == some (.ptr 0 24) && w2137.S3.reg .r8 == some (.load 0 304 8) &&
    w2137.S3.reg .r14 == some (.load 0 136 8) && loadSym w2137.S3.mem 0 24 8 == .retAddr &&
    loadSym w2137.S3.mem 0 1312 8 == .bin .add .W64 (.load 0 48 8) (.lit 1) &&
    loadSym w2137.S3.mem 0 1304 8 == .load 0 600 8 && loadSym w2137.S3.mem 0 1296 8 == .load 0 592 8 &&
    loadSym w2137.S3.mem 1 48 8 == .reg .r12 && loadSym w2137.S3.mem 1 24 8 == .lit 0 &&
    loadSym w2137.S3.mem 1 16 8 == .load 0 240 8 && loadSym w2137.S3.mem 1 8 8 == .load 0 232 8 &&
    loadSym w2137.S3.mem 1 0 8 == .load 0 224 8 && loadSym w2137.S3.mem 1 40 8 == .lit 0 &&
    loadSym w2137.S3.mem 1 32 8 == .lit 1 && loadSym w2137.S3.mem 0 1328 8 == .lit 1 &&
    loadSym w2137.S3.mem 0 1320 8 == .lit 0 && loadSym w2137.S3.mem 0 1336 8 == .lit 0 &&
    loadSym w2137.S3.mem 0 352 8 == .lit 0 && loadSym w2137.S3.mem 0 344 8 == .lit 1 &&
    loadSym w2137.S3.mem 0 336 8 == .lit 0 && loadSym w2137.S3.mem 0 240 8 == .load 0 240 8 &&
    writesWithin w2137.S3 [(0, 24, 32), (0, 240, 248), (0, 336, 360), (0, 1296, 1344), (1, 0, 56)] &&
    w2137.S3.regions == [5456, 56, 280, 24] &&
    keeps w2137.S4 [.rbx, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2137.S4.reg .rax == some (.load 0 240 8) && w2137.S4.reg .rsi == some (.lit 1) &&
    w2137.S4.reg .rdi == some (.load 0 952 8) && w2137.S4.reg .rbp == some (.ptr 0 376) &&
    w2137.S4.reg .rsp == some (.ptr 0 24) && loadSym w2137.S4.mem 0 24 8 == .retAddr &&
    loadSym w2137.S4.mem 0 1312 8 == .load 0 240 8 && loadSym w2137.S4.mem 0 1304 8 == .load 0 232 8 &&
    loadSym w2137.S4.mem 0 1296 8 == .load 0 224 8 && loadSym w2137.S4.mem 0 240 8 == .load 0 240 8 &&
    writesWithin w2137.S4 [(0, 24, 32), (0, 240, 248), (0, 1296, 1320)] && w2137.S4.regions == [5456, 56, 280, 24] &&
    csOk w2137.S5 && keeps w2137.S5 [.rdi, .r8, .r9, .r10, .r11] && w2137.S5.reg .rax == some (.load 0 240 8) &&
    w2137.S5.reg .rcx == some (.bin .add .W64 (.load 0 944 8) (.bin .mul .W64 (.reg .rbp) (.lit 8))) &&
    w2137.S5.reg .rdx == some (.lit 0) &&
    w2137.S5.reg .rsi == some (.bin .add .W64 (.load 0 232 8) (.bin .mul .W64 (.load 0 240 8) (.lit 8))) &&
    w2137.S5.reg .rsp == some (.ptr 0 32) && w2137.S5.mem == [] &&
    w2137.S5.regions == [5456, 56, 280, 24]) = true := by
  decide +kernel

theorem w2145_ok : (csOk w2145.S0 && keeps w2145.S0 [.rax, .rcx, .rsi, .r8, .r9, .r10, .r11] &&
    w2145.S0.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) && w2145.S0.reg .rdi == some (.load 1 0 8) &&
    w2145.S0.reg .rsp == some (.ptr 0 32) && loadSym w2145.S0.mem 2 0 8 == .load 1 0 8 &&
    writesWithin w2145.S0 [(2, 0, 8)] && w2145.S0.regions == [5456, 8, 8, 56, 280, 24] &&
    keeps w2145.S1 [.rbx, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2145.S1.reg .rax == some (.bin .add .W64 (.load 0 48 8) (.lit 1)) &&
    w2145.S1.reg .rcx == some (.bin .merge .W8 (.load 0 184 8) (.un .trunc .W8 (.load 0 192 1))) &&
    w2145.S1.reg .rdx == some (.load 0 56 8) && w2145.S1.reg .rsi == some (.load 0 960 8) &&
    w2145.S1.reg .rdi == some (.load 1 0 8) && w2145.S1.reg .rbp == some (.ptr 0 376) &&
    w2145.S1.reg .rsp == some (.ptr 0 32) && w2145.S1.reg .r8 == some (.load 0 304 8) &&
    loadSym w2145.S1.mem 3 48 8 == .reg .r12 && loadSym w2145.S1.mem 3 24 8 == .lit 0 &&
    loadSym w2145.S1.mem 3 16 8 == .bin .add .W64 (.bin .add .W64 (.reg .rdx) (.lit 1)) (.reg .rax) &&
    loadSym w2145.S1.mem 3 8 8 == .load 0 232 8 && loadSym w2145.S1.mem 3 0 8 == .load 0 224 8 &&
    loadSym w2145.S1.mem 3 40 8 == .lit 0 && loadSym w2145.S1.mem 3 32 8 == .lit 1 &&
    loadSym w2145.S1.mem 0 1328 8 == .lit 1 && loadSym w2145.S1.mem 0 1320 8 == .lit 0 &&
    loadSym w2145.S1.mem 0 1336 8 == .lit 0 && loadSym w2145.S1.mem 0 352 8 == .lit 0 &&
    loadSym w2145.S1.mem 0 344 8 == .lit 1 && loadSym w2145.S1.mem 0 336 8 == .lit 0 &&
    loadSym w2145.S1.mem 0 1312 8 == .bin .add .W64 (.bin .add .W64 (.reg .rdx) (.lit 1)) (.reg .rax) &&
    loadSym w2145.S1.mem 0 1304 8 == .load 0 232 8 && loadSym w2145.S1.mem 0 1296 8 == .load 0 224 8 &&
    loadSym w2145.S1.mem 0 240 8 == .bin .add .W64 (.bin .add .W64 (.reg .rdx) (.lit 1)) (.reg .rax) &&
    loadSym w2145.S1.mem 2 0 8 == .load 1 0 8 &&
    writesWithin w2145.S1 [(0, 240, 248), (0, 336, 360), (0, 1296, 1344), (2, 0, 8), (3, 0, 56)] &&
    w2145.S1.regions == [5456, 8, 8, 56, 280, 24] && keeps w2145.S2 [.r10, .r11, .r13] &&
    w2145.S2.reg .rax == some (.load 0 120 8) && w2145.S2.reg .rbx == some (.ptr 0 1296) &&
    w2145.S2.reg .rcx == some (.ptr 0 336) && w2145.S2.reg .rdx == some (.ptr 0 224) &&
    w2145.S2.reg .rsi == some (.load 0 136 8) && w2145.S2.reg .rdi == some (.ptr 0 1296) &&
    w2145.S2.reg .rbp == some (.ptr 0 376) && w2145.S2.reg .rsp == some (.ptr 0 8) &&
    w2145.S2.reg .r8 == some (.lit 1) && w2145.S2.reg .r9 == some (.lit 1) &&
    w2145.S2.reg .r12 == some (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) &&
    w2145.S2.reg .r14 == some (.load 0 136 8) && w2145.S2.reg .r15 == some (.load 0 160 8) &&
    loadSym w2145.S2.mem 0 8 8 == .retAddr && loadSym w2145.S2.mem 0 16 8 == .lit 0 &&
    loadSym w2145.S2.mem 0 352 8 == .load 0 120 8 && loadSym w2145.S2.mem 0 344 8 == .load 0 96 8 &&
    loadSym w2145.S2.mem 0 336 8 == .load 0 80 8 &&
loadSym w2145.S2.mem 0 240 8 == .ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8))
      (.load 0 88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8) &&
    loadSym w2145.S2.mem 0 232 8 == .load 0 72 8 && loadSym w2145.S2.mem 0 224 8 == .load 0 104 8 &&
    loadSym w2145.S2.mem 4 272 8 == .bin .add .W64 (.load 4 272 8) (.lit 1) &&
    loadSym w2145.S2.mem 5 8 8 == .load 0 600 8 && loadSym w2145.S2.mem 5 0 8 == .load 0 592 8 &&
    loadSym w2145.S2.mem 5 16 8 == .bin .add .W64 (.load 0 48 8) (.lit 1) &&
    loadSym w2145.S2.mem 0 1312 8 == .bin .add .W64 (.load 0 48 8) (.lit 1) &&
    loadSym w2145.S2.mem 0 1304 8 == .load 0 600 8 && loadSym w2145.S2.mem 0 1296 8 == .load 0 592 8 &&
    loadSym w2145.S2.mem 3 48 8 == .reg .r12 && loadSym w2145.S2.mem 3 24 8 == .lit 0 &&
    loadSym w2145.S2.mem 3 16 8 == .bin .add .W64 (.bin .add .W64 (.reg .rdx) (.lit 1)) (.reg .rax) &&
    loadSym w2145.S2.mem 3 8 8 == .load 0 232 8 && loadSym w2145.S2.mem 3 0 8 == .load 0 224 8 &&
    loadSym w2145.S2.mem 3 40 8 == .lit 0 && loadSym w2145.S2.mem 3 32 8 == .lit 1 &&
    loadSym w2145.S2.mem 0 1328 8 == .lit 1 && loadSym w2145.S2.mem 0 1320 8 == .lit 0 &&
    loadSym w2145.S2.mem 0 1336 8 == .lit 0 && loadSym w2145.S2.mem 2 0 8 == .load 1 0 8 &&
writesWithin w2145.S2 [(0, 8, 24), (0, 224, 248), (0, 336, 360), (0, 1296, 1344), (2, 0, 8), (3, 0, 56), (4, 272,
      280), (5, 0, 24)] && w2145.S2.regions == [5456, 8, 8, 56, 280, 24] && keeps w2145.S3 [.r9, .r10, .r11, .r13] &&
    w2145.S3.reg .rax == some (.lit 9223372036854775808) &&
    w2145.S3.reg .rbx == some (.bin .add .W64 (.load 4 272 8) (.lit 1)) &&
w2145.S3.reg .rcx == some (.ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0
      88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8)) &&
    w2145.S3.reg .rdx == some (.bin .add .W64 (.load 0 48 8) (.lit 1)) && w2145.S3.reg .rsi == some (.load 0 96 8) &&
    w2145.S3.reg .rdi == some (.load 0 136 8) && w2145.S3.reg .rbp == some (.ptr 0 376) &&
    w2145.S3.reg .rsp == some (.ptr 0 24) && w2145.S3.reg .r8 == some (.load 0 304 8) &&
    w2145.S3.reg .r12 == some (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) &&
    w2145.S3.reg .r14 == some (.load 0 136 8) && w2145.S3.reg .r15 == some (.load 0 160 8) &&
    loadSym w2145.S3.mem 0 24 8 == .retAddr &&
loadSym w2145.S3.mem 0 88 8 == .ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load
      0 88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8) &&
    loadSym w2145.S3.mem 4 272 8 == .bin .add .W64 (.load 4 272 8) (.lit 1) &&
    loadSym w2145.S3.mem 5 8 8 == .load 0 600 8 && loadSym w2145.S3.mem 5 0 8 == .load 0 592 8 &&
    loadSym w2145.S3.mem 5 16 8 == .bin .add .W64 (.load 0 48 8) (.lit 1) &&
    loadSym w2145.S3.mem 0 1312 8 == .bin .add .W64 (.load 0 48 8) (.lit 1) &&
    loadSym w2145.S3.mem 0 1304 8 == .load 0 600 8 && loadSym w2145.S3.mem 0 1296 8 == .load 0 592 8 &&
    loadSym w2145.S3.mem 3 48 8 == .reg .r12 && loadSym w2145.S3.mem 3 24 8 == .lit 0 &&
    loadSym w2145.S3.mem 3 16 8 == .bin .add .W64 (.bin .add .W64 (.reg .rdx) (.lit 1)) (.reg .rax) &&
    loadSym w2145.S3.mem 3 8 8 == .load 0 232 8 && loadSym w2145.S3.mem 3 0 8 == .load 0 224 8 &&
    loadSym w2145.S3.mem 3 40 8 == .lit 0 && loadSym w2145.S3.mem 3 32 8 == .lit 1 &&
    loadSym w2145.S3.mem 0 1328 8 == .lit 1 && loadSym w2145.S3.mem 0 1320 8 == .lit 0 &&
    loadSym w2145.S3.mem 0 1336 8 == .lit 0 && loadSym w2145.S3.mem 0 352 8 == .lit 0 &&
    loadSym w2145.S3.mem 0 344 8 == .lit 1 && loadSym w2145.S3.mem 0 336 8 == .lit 0 &&
    loadSym w2145.S3.mem 0 240 8 == .bin .add .W64 (.bin .add .W64 (.reg .rdx) (.lit 1)) (.reg .rax) &&
    loadSym w2145.S3.mem 2 0 8 == .load 1 0 8 &&
writesWithin w2145.S3 [(0, 24, 32), (0, 88, 96), (0, 240, 248), (0, 336, 360), (0, 1296, 1344), (2, 0, 8), (3, 0, 56),
      (4, 272, 280), (5, 0, 24)] && w2145.S3.regions == [5456, 8, 8, 56, 280, 24] &&
    keeps w2145.S4 [.r9, .r10, .r11, .r12, .r13, .r15] &&
    w2145.S4.reg .rax == some (.bin .add .W64 (.load 0 48 8) (.lit 1)) &&
    w2145.S4.reg .rbx == some (.load 4 272 8) &&
    w2145.S4.reg .rcx == some (.bin .merge .W8 (.load 0 184 8) (.un .trunc .W8 (.load 0 192 1))) &&
    w2145.S4.reg .rdx == some (.load 0 56 8) && w2145.S4.reg .rsi == some (.load 0 960 8) &&
    w2145.S4.reg .rdi == some (.load 0 208 8) && w2145.S4.reg .rbp == some (.ptr 0 376) &&
    w2145.S4.reg .rsp == some (.ptr 0 24) && w2145.S4.reg .r8 == some (.load 0 304 8) &&
    w2145.S4.reg .r14 == some (.load 0 136 8) && loadSym w2145.S4.mem 0 24 8 == .retAddr &&
    loadSym w2145.S4.mem 0 1312 8 == .bin .add .W64 (.load 0 48 8) (.lit 1) &&
    loadSym w2145.S4.mem 0 1304 8 == .load 0 600 8 && loadSym w2145.S4.mem 0 1296 8 == .load 0 592 8 &&
    loadSym w2145.S4.mem 3 48 8 == .reg .r12 && loadSym w2145.S4.mem 3 24 8 == .lit 0 &&
    loadSym w2145.S4.mem 3 16 8 == .bin .add .W64 (.bin .add .W64 (.reg .rdx) (.lit 1)) (.reg .rax) &&
    loadSym w2145.S4.mem 3 8 8 == .load 0 232 8 && loadSym w2145.S4.mem 3 0 8 == .load 0 224 8 &&
    loadSym w2145.S4.mem 3 40 8 == .lit 0 && loadSym w2145.S4.mem 3 32 8 == .lit 1 &&
    loadSym w2145.S4.mem 0 1328 8 == .lit 1 && loadSym w2145.S4.mem 0 1320 8 == .lit 0 &&
    loadSym w2145.S4.mem 0 1336 8 == .lit 0 && loadSym w2145.S4.mem 0 352 8 == .lit 0 &&
    loadSym w2145.S4.mem 0 344 8 == .lit 1 && loadSym w2145.S4.mem 0 336 8 == .lit 0 &&
    loadSym w2145.S4.mem 0 240 8 == .bin .add .W64 (.bin .add .W64 (.reg .rdx) (.lit 1)) (.reg .rax) &&
    loadSym w2145.S4.mem 2 0 8 == .load 1 0 8 &&
    writesWithin w2145.S4 [(0, 24, 32), (0, 240, 248), (0, 336, 360), (0, 1296, 1344), (2, 0, 8), (3, 0, 56)] &&
    w2145.S4.regions == [5456, 8, 8, 56, 280, 24] &&
    keeps w2145.S5 [.rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2145.S5.reg .rax == some (.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.lit 1)) (.reg .rax)) &&
    w2145.S5.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) && w2145.S5.reg .rsi == some (.lit 1) &&
    w2145.S5.reg .rdi == some (.load 0 952 8) && w2145.S5.reg .rbp == some (.ptr 0 376) &&
    w2145.S5.reg .rsp == some (.ptr 0 24) && loadSym w2145.S5.mem 0 24 8 == .retAddr &&
    loadSym w2145.S5.mem 0 1312 8 == .bin .add .W64 (.bin .add .W64 (.reg .rdx) (.lit 1)) (.reg .rax) &&
    loadSym w2145.S5.mem 0 1304 8 == .load 0 232 8 && loadSym w2145.S5.mem 0 1296 8 == .load 0 224 8 &&
    loadSym w2145.S5.mem 0 240 8 == .bin .add .W64 (.bin .add .W64 (.reg .rdx) (.lit 1)) (.reg .rax) &&
    loadSym w2145.S5.mem 2 0 8 == .load 1 0 8 &&
    writesWithin w2145.S5 [(0, 24, 32), (0, 240, 248), (0, 1296, 1320), (2, 0, 8)] &&
    w2145.S5.regions == [5456, 8, 8, 56, 280, 24]) = true := by
  decide +kernel

theorem w2163_ok : (
    keeps w2163.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2163.S0.reg .rbp == some (.ptr 0 376) && w2163.S0.reg .rsp == some (.ptr 0 32) && w2163.S0.mem == [] &&
    w2163.S0.regions == [5456] && keeps w2163.S1 [.rax, .rbx, .rsi, .rdi, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2163.S1.reg .rcx == some (.load 0 936 8) && w2163.S1.reg .rdx == some (.lit 0) &&
    w2163.S1.reg .rbp == some (.ptr 0 376) && w2163.S1.reg .rsp == some (.ptr 0 32) &&
    w2163.S1.reg .r8 == some (.load 0 304 8) && loadSym w2163.S1.mem 0 352 8 == .lit 0 &&
    loadSym w2163.S1.mem 0 344 8 == .reg .rax && loadSym w2163.S1.mem 0 336 8 == .reg .r14 &&
    writesWithin w2163.S1 [(0, 336, 360)] && w2163.S1.regions == [5456]) = true := by
  decide +kernel

theorem w2171_ok : (
    keeps w2171.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2171.S0.reg .rbp == some (.ptr 0 376) && w2171.S0.reg .rsp == some (.ptr 0 32) && w2171.S0.mem == [] &&
    w2171.S0.regions == [5456, 16, 32, 32, 56, 280, 24] &&
    keeps w2171.S1 [.rax, .rbx, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2171.S1.reg .rsi == some (.bin .xor .W64 (.bin .shr .W64 (.reg .r12) (.reg .rdx)) (.lit 1)) &&
    w2171.S1.reg .rbp == some (.ptr 0 376) && w2171.S1.reg .rsp == some (.ptr 0 32) && w2171.S1.mem == [] &&
    w2171.S1.regions == [5456, 16, 32, 32, 56, 280, 24] &&
    keeps w2171.S2 [.rbx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2171.S2.reg .rax == some (.bin .add .W64 (.lit 32) (.reg .rax)) &&
    w2171.S2.reg .rcx == some (.bin .add .W64 (.lit 24) (.reg .rcx)) &&
    w2171.S2.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) &&
w2171.S2.reg .rsi == some (.bin .shl .W64 (.bin .xor .W64 (.bin .shr .W64 (.reg .r12) (.reg .rdx)) (.lit 1)) (.lit 5))
      && w2171.S2.reg .rdi == some (.load 1 0 8) && w2171.S2.reg .rbp == some (.ptr 0 376) &&
    w2171.S2.reg .rsp == some (.ptr 0 32) && loadSym w2171.S2.mem 3 24 8 == .load 2 24 8 &&
    loadSym w2171.S2.mem 3 16 8 == .load 2 16 8 && loadSym w2171.S2.mem 3 8 8 == .load 2 8 8 &&
    loadSym w2171.S2.mem 3 0 8 == .load 2 0 8 && writesWithin w2171.S2 [(3, 0, 32)] &&
    w2171.S2.regions == [5456, 16, 32, 32, 56, 280, 24] &&
    keeps w2171.S3 [.rbx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2171.S3.reg .rax == some (.bin .add .W64 (.load 0 48 8) (.lit 1)) &&
    w2171.S3.reg .rcx == some (.bin .merge .W8 (.load 0 184 8) (.un .trunc .W8 (.load 0 192 1))) &&
    w2171.S3.reg .rdx == some (.load 0 56 8) && w2171.S3.reg .rsi == some (.load 0 960 8) &&
    w2171.S3.reg .rdi == some (.load 1 0 8) && w2171.S3.reg .rbp == some (.ptr 0 376) &&
    w2171.S3.reg .rsp == some (.ptr 0 32) && loadSym w2171.S3.mem 4 48 8 == .reg .r12 &&
    loadSym w2171.S3.mem 4 24 8 == .load 0 336 8 && loadSym w2171.S3.mem 4 16 8 == .load 0 1312 8 &&
    loadSym w2171.S3.mem 4 8 8 == .load 0 1304 8 && loadSym w2171.S3.mem 4 0 8 == .load 0 1296 8 &&
    loadSym w2171.S3.mem 4 40 8 == .reg .r14 && loadSym w2171.S3.mem 4 32 8 == .load 0 344 8 &&
    loadSym w2171.S3.mem 0 1328 8 == .load 0 344 8 && loadSym w2171.S3.mem 0 1320 8 == .load 0 336 8 &&
    loadSym w2171.S3.mem 0 1336 8 == .reg .r14 && loadSym w2171.S3.mem 0 352 8 == .reg .r14 &&
    loadSym w2171.S3.mem 3 24 8 == .load 2 24 8 && loadSym w2171.S3.mem 3 16 8 == .load 2 16 8 &&
    loadSym w2171.S3.mem 3 8 8 == .load 2 8 8 && loadSym w2171.S3.mem 3 0 8 == .load 2 0 8 &&
    writesWithin w2171.S3 [(0, 352, 360), (0, 1320, 1344), (3, 0, 32), (4, 0, 56)] &&
    w2171.S3.regions == [5456, 16, 32, 32, 56, 280, 24] && keeps w2171.S4 [.r10, .r11, .r13] &&
    w2171.S4.reg .rax == some (.load 0 120 8) && w2171.S4.reg .rbx == some (.ptr 0 1296) &&
    w2171.S4.reg .rcx == some (.ptr 0 336) && w2171.S4.reg .rdx == some (.ptr 0 224) &&
    w2171.S4.reg .rsi == some (.load 0 136 8) && w2171.S4.reg .rdi == some (.ptr 0 1296) &&
    w2171.S4.reg .rbp == some (.ptr 0 376) && w2171.S4.reg .rsp == some (.ptr 0 8) &&
    w2171.S4.reg .r8 == some (.lit 1) && w2171.S4.reg .r9 == some (.lit 1) &&
    w2171.S4.reg .r12 == some (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) &&
    w2171.S4.reg .r14 == some (.load 0 136 8) && w2171.S4.reg .r15 == some (.load 0 160 8) &&
    loadSym w2171.S4.mem 0 8 8 == .retAddr && loadSym w2171.S4.mem 0 16 8 == .lit 0 &&
    loadSym w2171.S4.mem 0 352 8 == .load 0 120 8 && loadSym w2171.S4.mem 0 344 8 == .load 0 96 8 &&
    loadSym w2171.S4.mem 0 336 8 == .load 0 80 8 &&
loadSym w2171.S4.mem 0 240 8 == .ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8))
      (.load 0 88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8) &&
    loadSym w2171.S4.mem 0 232 8 == .load 0 72 8 && loadSym w2171.S4.mem 0 224 8 == .load 0 104 8 &&
    loadSym w2171.S4.mem 5 272 8 == .bin .add .W64 (.load 5 272 8) (.lit 1) &&
    loadSym w2171.S4.mem 6 8 8 == .load 0 600 8 && loadSym w2171.S4.mem 6 0 8 == .load 0 592 8 &&
    loadSym w2171.S4.mem 6 16 8 == .bin .add .W64 (.load 0 48 8) (.lit 1) &&
    loadSym w2171.S4.mem 0 1312 8 == .bin .add .W64 (.load 0 48 8) (.lit 1) &&
    loadSym w2171.S4.mem 0 1304 8 == .load 0 600 8 && loadSym w2171.S4.mem 0 1296 8 == .load 0 592 8 &&
    loadSym w2171.S4.mem 4 48 8 == .reg .r12 && loadSym w2171.S4.mem 4 24 8 == .load 0 336 8 &&
    loadSym w2171.S4.mem 4 16 8 == .load 0 1312 8 && loadSym w2171.S4.mem 4 8 8 == .load 0 1304 8 &&
    loadSym w2171.S4.mem 4 0 8 == .load 0 1296 8 && loadSym w2171.S4.mem 4 40 8 == .reg .r14 &&
    loadSym w2171.S4.mem 4 32 8 == .load 0 344 8 && loadSym w2171.S4.mem 0 1328 8 == .load 0 344 8 &&
    loadSym w2171.S4.mem 0 1320 8 == .load 0 336 8 && loadSym w2171.S4.mem 0 1336 8 == .reg .r14 &&
    loadSym w2171.S4.mem 3 24 8 == .load 2 24 8 && loadSym w2171.S4.mem 3 16 8 == .load 2 16 8 &&
    loadSym w2171.S4.mem 3 8 8 == .load 2 8 8 && loadSym w2171.S4.mem 3 0 8 == .load 2 0 8 &&
writesWithin w2171.S4 [(0, 8, 24), (0, 224, 248), (0, 336, 360), (0, 1296, 1344), (3, 0, 32), (4, 0, 56), (5, 272,
      280), (6, 0, 24)] && w2171.S4.regions == [5456, 16, 32, 32, 56, 280, 24] &&
    keeps w2171.S5 [.r8, .r9, .r10, .r11, .r13] && w2171.S5.reg .rax == some (.lit 9223372036854775808) &&
    w2171.S5.reg .rbx == some (.bin .add .W64 (.load 5 272 8) (.lit 1)) &&
w2171.S5.reg .rcx == some (.ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0
      88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8)) &&
    w2171.S5.reg .rdx == some (.bin .add .W64 (.load 0 48 8) (.lit 1)) && w2171.S5.reg .rsi == some (.load 0 96 8) &&
    w2171.S5.reg .rdi == some (.load 0 136 8) && w2171.S5.reg .rbp == some (.ptr 0 376) &&
    w2171.S5.reg .rsp == some (.ptr 0 24) &&
    w2171.S5.reg .r12 == some (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) &&
    w2171.S5.reg .r14 == some (.load 0 136 8) && w2171.S5.reg .r15 == some (.load 0 160 8) &&
    loadSym w2171.S5.mem 0 24 8 == .retAddr &&
loadSym w2171.S5.mem 0 88 8 == .ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load
      0 88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8) &&
    loadSym w2171.S5.mem 5 272 8 == .bin .add .W64 (.load 5 272 8) (.lit 1) &&
    loadSym w2171.S5.mem 6 8 8 == .load 0 600 8 && loadSym w2171.S5.mem 6 0 8 == .load 0 592 8 &&
    loadSym w2171.S5.mem 6 16 8 == .bin .add .W64 (.load 0 48 8) (.lit 1) &&
    loadSym w2171.S5.mem 0 1312 8 == .bin .add .W64 (.load 0 48 8) (.lit 1) &&
    loadSym w2171.S5.mem 0 1304 8 == .load 0 600 8 && loadSym w2171.S5.mem 0 1296 8 == .load 0 592 8 &&
    loadSym w2171.S5.mem 4 48 8 == .reg .r12 && loadSym w2171.S5.mem 4 24 8 == .load 0 336 8 &&
    loadSym w2171.S5.mem 4 16 8 == .load 0 1312 8 && loadSym w2171.S5.mem 4 8 8 == .load 0 1304 8 &&
    loadSym w2171.S5.mem 4 0 8 == .load 0 1296 8 && loadSym w2171.S5.mem 4 40 8 == .reg .r14 &&
    loadSym w2171.S5.mem 4 32 8 == .load 0 344 8 && loadSym w2171.S5.mem 0 1328 8 == .load 0 344 8 &&
    loadSym w2171.S5.mem 0 1320 8 == .load 0 336 8 && loadSym w2171.S5.mem 0 1336 8 == .reg .r14 &&
    loadSym w2171.S5.mem 0 352 8 == .reg .r14 && loadSym w2171.S5.mem 3 24 8 == .load 2 24 8 &&
    loadSym w2171.S5.mem 3 16 8 == .load 2 16 8 && loadSym w2171.S5.mem 3 8 8 == .load 2 8 8 &&
    loadSym w2171.S5.mem 3 0 8 == .load 2 0 8 &&
writesWithin w2171.S5 [(0, 24, 32), (0, 88, 96), (0, 352, 360), (0, 1296, 1344), (3, 0, 32), (4, 0, 56), (5, 272,
      280), (6, 0, 24)] && w2171.S5.regions == [5456, 16, 32, 32, 56, 280, 24] &&
    keeps w2171.S6 [.r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w2171.S6.reg .rax == some (.bin .add .W64 (.load 0 48 8) (.lit 1)) &&
    w2171.S6.reg .rbx == some (.load 5 272 8) &&
    w2171.S6.reg .rcx == some (.bin .merge .W8 (.load 0 184 8) (.un .trunc .W8 (.load 0 192 1))) &&
    w2171.S6.reg .rdx == some (.load 0 56 8) && w2171.S6.reg .rsi == some (.load 0 960 8) &&
    w2171.S6.reg .rdi == some (.load 0 208 8) && w2171.S6.reg .rbp == some (.ptr 0 376) &&
    w2171.S6.reg .rsp == some (.ptr 0 24) && w2171.S6.reg .r14 == some (.load 0 136 8) &&
    loadSym w2171.S6.mem 0 24 8 == .retAddr &&
    loadSym w2171.S6.mem 0 1312 8 == .bin .add .W64 (.load 0 48 8) (.lit 1) &&
    loadSym w2171.S6.mem 0 1304 8 == .load 0 600 8 && loadSym w2171.S6.mem 0 1296 8 == .load 0 592 8 &&
    loadSym w2171.S6.mem 4 48 8 == .reg .r12 && loadSym w2171.S6.mem 4 24 8 == .load 0 336 8 &&
    loadSym w2171.S6.mem 4 16 8 == .load 0 1312 8 && loadSym w2171.S6.mem 4 8 8 == .load 0 1304 8 &&
    loadSym w2171.S6.mem 4 0 8 == .load 0 1296 8 && loadSym w2171.S6.mem 4 40 8 == .reg .r14 &&
    loadSym w2171.S6.mem 4 32 8 == .load 0 344 8 && loadSym w2171.S6.mem 0 1328 8 == .load 0 344 8 &&
    loadSym w2171.S6.mem 0 1320 8 == .load 0 336 8 && loadSym w2171.S6.mem 0 1336 8 == .reg .r14 &&
    loadSym w2171.S6.mem 0 352 8 == .reg .r14 && loadSym w2171.S6.mem 3 24 8 == .load 2 24 8 &&
    loadSym w2171.S6.mem 3 16 8 == .load 2 16 8 && loadSym w2171.S6.mem 3 8 8 == .load 2 8 8 &&
    loadSym w2171.S6.mem 3 0 8 == .load 2 0 8 &&
    writesWithin w2171.S6 [(0, 24, 32), (0, 352, 360), (0, 1296, 1344), (3, 0, 32), (4, 0, 56)] &&
    w2171.S6.regions == [5456, 16, 32, 32, 56, 280, 24]) = true := by
  decide +kernel

theorem w2233_ok : (keeps w2233.S0 [.r10, .r11, .r13, .r14] && w2233.S0.reg .rax == some (.load 0 120 8) &&
    w2233.S0.reg .rbx == some (.ptr 0 1296) && w2233.S0.reg .rcx == some (.ptr 0 336) &&
    w2233.S0.reg .rdx == some (.ptr 0 224) && w2233.S0.reg .rsi == some (.reg .r14) &&
    w2233.S0.reg .rdi == some (.ptr 0 1296) && w2233.S0.reg .rbp == some (.ptr 0 376) &&
    w2233.S0.reg .rsp == some (.ptr 0 8) && w2233.S0.reg .r8 == some (.lit 1) && w2233.S0.reg .r9 == some (.lit 1) &&
    w2233.S0.reg .r12 == some (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) &&
    w2233.S0.reg .r15 == some (.load 0 160 8) && loadSym w2233.S0.mem 0 8 8 == .retAddr &&
    loadSym w2233.S0.mem 0 16 8 == .lit 0 && loadSym w2233.S0.mem 0 352 8 == .load 0 120 8 &&
    loadSym w2233.S0.mem 0 344 8 == .load 0 96 8 && loadSym w2233.S0.mem 0 336 8 == .load 0 80 8 &&
loadSym w2233.S0.mem 0 240 8 == .ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8))
      (.load 0 88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8) &&
    loadSym w2233.S0.mem 0 232 8 == .load 0 72 8 && loadSym w2233.S0.mem 0 224 8 == .load 0 104 8 &&
    loadSym w2233.S0.mem 1 272 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w2233.S0.mem 2 8 8 == .load 0 1304 8 && loadSym w2233.S0.mem 2 0 8 == .load 0 1296 8 &&
    loadSym w2233.S0.mem 2 16 8 == .load 0 1312 8 &&
    writesWithin w2233.S0 [(0, 8, 24), (0, 224, 248), (0, 336, 360), (1, 272, 280), (2, 0, 24)] &&
    w2233.S0.regions == [5456, 280, 24] && keeps w2233.S1 [.r8, .r9, .r10, .r11, .r13, .r14] &&
    w2233.S1.reg .rax == some (.lit 9223372036854775808) &&
    w2233.S1.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
w2233.S1.reg .rcx == some (.ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0
      88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8)) &&
    w2233.S1.reg .rdx == some (.load 0 1312 8) && w2233.S1.reg .rsi == some (.load 0 96 8) &&
    w2233.S1.reg .rdi == some (.reg .r14) && w2233.S1.reg .rbp == some (.ptr 0 376) &&
    w2233.S1.reg .rsp == some (.ptr 0 24) &&
    w2233.S1.reg .r12 == some (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) &&
    w2233.S1.reg .r15 == some (.load 0 160 8) && loadSym w2233.S1.mem 0 24 8 == .retAddr &&
loadSym w2233.S1.mem 0 88 8 == .ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load
      0 88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8) &&
    loadSym w2233.S1.mem 1 272 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w2233.S1.mem 2 8 8 == .load 0 1304 8 && loadSym w2233.S1.mem 2 0 8 == .load 0 1296 8 &&
    loadSym w2233.S1.mem 2 16 8 == .load 0 1312 8 &&
    writesWithin w2233.S1 [(0, 24, 32), (0, 88, 96), (1, 272, 280), (2, 0, 24)] &&
    w2233.S1.regions == [5456, 280, 24]) = true := by
  decide +kernel

theorem w2257_ok : (keeps w2257.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w2257.S0.reg .rbx == some (.reg .rax) && w2257.S0.reg .rdi == some (.ptr 0 656) &&
    w2257.S0.reg .rbp == some (.ptr 0 376) && w2257.S0.reg .rsp == some (.ptr 0 24) &&
    w2257.S0.reg .r14 == some (.reg .rdx) && loadSym w2257.S0.mem 0 24 8 == .retAddr &&
    writesWithin w2257.S0 [(0, 24, 32)] && w2257.S0.regions == [5456]) = true := by
  decide +kernel

theorem w2261_ok : (keeps w2261.S0 [.rbx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2261.S0.reg .rax == some (.ptr 0 664) && w2261.S0.reg .rcx == some (.bin .add .W64 (.reg .r13) (.lit 2)) &&
    w2261.S0.reg .rdx == some (.reg .r14) && w2261.S0.reg .rsi == some (.reg .rbx) &&
    w2261.S0.reg .rdi == some (.ptr 0 224) && w2261.S0.reg .rbp == some (.ptr 0 376) &&
    w2261.S0.reg .rsp == some (.ptr 0 24) && loadSym w2261.S0.mem 0 24 8 == .retAddr &&
    loadSym w2261.S0.mem 0 688 8 == .load 0 1256 8 && loadSym w2261.S0.mem 0 680 8 == .load 0 1248 8 &&
    loadSym w2261.S0.mem 0 672 8 == .load 0 1240 8 && loadSym w2261.S0.mem 0 664 8 == .load 0 1232 8 &&
    loadSym w2261.S0.mem 0 712 8 == .load 0 1280 8 && loadSym w2261.S0.mem 0 704 8 == .load 0 1272 8 &&
    loadSym w2261.S0.mem 0 696 8 == .load 0 1264 8 && loadSym w2261.S0.mem 0 656 8 == .reg .r15 &&
    writesWithin w2261.S0 [(0, 24, 32), (0, 656, 720)] && w2261.S0.regions == [5456]) = true := by
  decide +kernel

theorem w2273_ok : (keeps w2273.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2273.S0.reg .rax == some (.load 0 240 8) && w2273.S0.reg .rbp == some (.ptr 0 376) &&
    w2273.S0.reg .rsp == some (.ptr 0 32) && w2273.S0.mem == [] && w2273.S0.regions == [5456] &&
    keeps w2273.S1 [.rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w2273.S1.reg .rax == some (.bin .add .W64 (.lit 18446744073709551614) (.load 0 240 8)) &&
    w2273.S1.reg .rcx == some (.load 0 128 8) && w2273.S1.reg .rbp == some (.ptr 0 376) &&
    w2273.S1.reg .rsp == some (.ptr 0 32) && w2273.S1.reg .r15 == some (.load 0 232 8) &&
    loadSym w2273.S1.mem 0 920 8 == .load 0 128 8 && loadSym w2273.S1.mem 0 600 8 == .reg .r14 &&
    loadSym w2273.S1.mem 0 592 8 == .reg .rbx && writesWithin w2273.S1 [(0, 592, 608), (0, 920, 928)] &&
    w2273.S1.regions == [5456] && keeps w2273.S2 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w2273.S2.reg .rax == some (.bin .add .W64 (.lit 18446744073709551614) (.load 0 240 8)) &&
    w2273.S2.reg .rbx == some (.load 0 120 8) && w2273.S2.reg .rcx == some (.load 0 128 8) &&
    w2273.S2.reg .rbp == some (.ptr 0 376) && w2273.S2.reg .rsp == some (.ptr 0 32) &&
    w2273.S2.reg .r15 == some (.load 0 232 8) && loadSym w2273.S2.mem 0 920 8 == .load 0 128 8 &&
    loadSym w2273.S2.mem 0 600 8 == .reg .r14 && loadSym w2273.S2.mem 0 592 8 == .reg .rbx &&
    writesWithin w2273.S2 [(0, 592, 608), (0, 920, 928)] && w2273.S2.regions == [5456] &&
    keeps w2273.S3 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w2273.S3.reg .rax == some (.bin .add .W64 (.lit 18446744073709551614) (.load 0 240 8)) &&
    w2273.S3.reg .rbx == some (.load 0 120 8) && w2273.S3.reg .rcx == some (.load 0 128 8) &&
    w2273.S3.reg .rbp == some (.ptr 0 376) && w2273.S3.reg .rsp == some (.ptr 0 32) &&
    w2273.S3.reg .r15 == some (.load 0 232 8) && loadSym w2273.S3.mem 0 920 8 == .load 0 128 8 &&
    loadSym w2273.S3.mem 0 600 8 == .reg .r14 && loadSym w2273.S3.mem 0 592 8 == .reg .rbx &&
    writesWithin w2273.S3 [(0, 592, 608), (0, 920, 928)] && w2273.S3.regions == [5456] &&
    keeps w2273.S4 [.r8, .r9, .r10, .r11, .r13] && w2273.S4.reg .rax == some (.lit 8) &&
    w2273.S4.reg .rbx == some (.load 0 120 8) && w2273.S4.reg .rcx == some (.load 0 56 8) &&
    w2273.S4.reg .rdx == some (.ptr 0 1296) &&
w2273.S4.reg .rsi == some (.un .trunc .W32 (.label
      "_RINvNvMCs48I2BCgYXOC_15stable_parallelNtB5_4Task3new4callNCINvB5_8for_eachNCINvB5_11map_c\
        ollectTINtNtCsaWpKMZoDXGk_5alloc3vec3VecNtNtNtCskB3gjX9qNab_17stable_primitives5field6gf2_\
        643F64EIB1x_NtNtB27_8gf2_64x24F128EENCNvNtCs0YqWd25m9hN_10stable_pcs11whir_induce12induce_\
        basis0E0E0EB3x_"
      )) && w2273.S4.reg .rdi == some (.reg .r13) && w2273.S4.reg .rbp == some (.ptr 0 376) &&
    w2273.S4.reg .rsp == some (.ptr 0 24) && w2273.S4.reg .r12 == some (.ptr 0 1296) &&
    w2273.S4.reg .r14 == some (.ptr 0 1048) && w2273.S4.reg .r15 == some (.load 0 232 8) &&
    loadSym w2273.S4.mem 0 24 8 == .retAddr && loadSym w2273.S4.mem 0 1344 8 == .lit 8 &&
    loadSym w2273.S4.mem 0 1336 8 == .reg .r13 &&
    loadSym w2273.S4.mem 0 1328 8 == .bin .add .W64 (.load 0 232 8) (.lit 32) &&
    loadSym w2273.S4.mem 0 1320 8 == .ptr 0 1048 && loadSym w2273.S4.mem 0 1312 8 == .reg .r13 &&
    loadSym w2273.S4.mem 0 1304 8 == .load 0 56 8 && loadSym w2273.S4.mem 0 1296 8 == .ptr 0 920 &&
    loadSym w2273.S4.mem 0 344 8 == .lit 8 && loadSym w2273.S4.mem 0 336 8 == .lit 0 &&
    loadSym w2273.S4.mem 0 1048 8 == .bin .shr .W32 (.load 0 128 8) (.lit 1) &&
    loadSym w2273.S4.mem 0 920 8 == .load 0 128 8 && loadSym w2273.S4.mem 0 600 8 == .reg .r14 &&
    loadSym w2273.S4.mem 0 592 8 == .reg .rbx &&
writesWithin w2273.S4 [(0, 24, 32), (0, 336, 352), (0, 592, 608), (0, 920, 928), (0, 1048, 1056), (0, 1296, 1352)] &&
    w2273.S4.regions == [5456] && keeps w2273.S5 [.rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w2273.S5.reg .rax == some (.bin .shl .W64 (.reg .r13) (.lit 4)) && w2273.S5.reg .rbx == some (.load 0 120 8) &&
    w2273.S5.reg .rcx == some (.bin .shr .W32 (.load 0 128 8) (.lit 1)) && w2273.S5.reg .rsi == some (.lit 8) &&
w2273.S5.reg .rdi == some (.bin .add .W64 (.bin .shl .W64 (.reg .r13) (.lit 4)) (.bin .mul .W64 (.bin .shl .W64 (.reg
      .r13) (.lit 4)) (.lit 2))) && w2273.S5.reg .rbp == some (.ptr 0 376) &&
    w2273.S5.reg .rsp == some (.ptr 0 24) && w2273.S5.reg .r15 == some (.load 0 232 8) &&
    loadSym w2273.S5.mem 0 24 8 == .retAddr &&
    loadSym w2273.S5.mem 0 1048 8 == .bin .shr .W32 (.load 0 128 8) (.lit 1) &&
    loadSym w2273.S5.mem 0 920 8 == .load 0 128 8 && loadSym w2273.S5.mem 0 600 8 == .reg .r14 &&
    loadSym w2273.S5.mem 0 592 8 == .reg .rbx &&
    writesWithin w2273.S5 [(0, 24, 32), (0, 592, 608), (0, 920, 928), (0, 1048, 1056)] &&
    w2273.S5.regions == [5456]) = true := by
  decide +kernel

end

end X86.Pilot.StackOpenWalksW13
