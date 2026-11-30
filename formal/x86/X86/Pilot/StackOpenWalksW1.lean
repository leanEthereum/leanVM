module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym

/-!
# `stack_open::open`: the walks from directives 283 to 479

From `scripts/walkgen.py Stack_open_open` (its draft's walks starting in this range, the cuts of the whole function).
Region 0 is the stack, 5456 bytes up to the return address's end (the body's RSP, `B m`, at 32), each walk's decided
check (`wI_ok`) its leaves' registers, writes and regions.
-/

namespace X86.Pilot.StackOpenWalksW1

open X86.Sym X86.Code.F.Stack_open_open

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w283` from directive 283, `leaq 1128(%rsp), %rbx`. -/
def S283 : SState := (init [5456] [(.r14, .ptr 0 224), (.rbx, .ptr 0 720), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w288` from directive 288, `movq 88(%rsp), %rax`. -/
def S288 : SState := (init [5456] [(.r14, .ptr 0 224), (.rbx, .ptr 0 1160), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w309` from directive 309, `movq %rax, %rbx`. -/
def S309 : SState := (init [5456] [(.rbx, .ptr 0 1160), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w331` from directive 331, `xorl %ecx, %ecx`. -/
def S331 : SState := (init [5456] [(.r12, .ptr 0 656), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w353` from directive 353, `.LStack_open_open_45:`; regions 1 at `.reg .rbp`, 2 at `.load 1 0 8`. -/
def S353 : SState := (((init [5456, 8, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rbp) 1 0).withAlias
    (.load 1 0 8) 2 0
/-- Walk `w362` from directive 362, `cmpq $64, 704(%rsp)`. -/
def S362 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w369` from directive 369, `cmpq $0, 688(%rsp)`. -/
def S369 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w373` from directive 373, `.LStack_open_open_48:`. -/
def S373 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w380` from directive 380, `.LStack_open_open_49:`. -/
def S380 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w385` from directive 385, `.LStack_open_open_51:`; regions 1 at `.bin .add .W64 (.reg .r15) (.reg .rcx)`
-8, 2 at `.bin .add .W64 (.ptr 0 32) (.reg .rcx)`, 3 at `.reg .r15`, 4 at `.bin .add .W64 (.load 3 8 8) (.bin
.mul .W64 (.load 3 16 8) (.lit 8))`. -/
def S385 : SState := (((((init [5456, 16, 1248, 24, 8] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64
    (.reg .r15) (.reg .rcx)) 1 8).withAlias (.bin .add .W64 (.ptr 0 32) (.reg .rcx)) 2 0).withAlias (.reg .r15) 3
    0).withAlias (.bin .add .W64 (.load 3 8 8) (.bin .mul .W64 (.load 3 16 8) (.lit 8))) 4 0
/-- Walk `w407` from directive 407, `movq %r12, %rdi`; regions 1 at `.reg .r15`, 2 at `.bin .add .W64 (.load 1 8
8) (.bin .mul .W64 (.reg .r14) (.lit 8))`. -/
def S407 : SState := (((init [5456, 24, 8] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r15) 1 0).withAlias
    (.bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.reg .r14) (.lit 8))) 2 0
/-- Walk `w419` from directive 419, `testq %rax, %rax`; regions 1 at `.reg .rax`, 2 at `.bin .add .W64 (.lit 24)
(.bin .add .W64 (.load 0 368 8) (.reg .r13))` -24. -/
def S419 : SState := (((init [5456, 8, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rax) 1 0).withAlias
    (.bin .add .W64 (.lit 24) (.bin .add .W64 (.load 0 368 8) (.reg .r13))) 2 24
/-- Walk `w427` from directive 427, `.LStack_open_open_109:`; regions 1 at `.bin .add .W64 (.lit 24) (.bin .add
.W64 (.load 0 368 8) (.reg .r13))` -24. -/
def S427 : SState := ((init [5456, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.lit 24) (.bin
    .add .W64 (.load 0 368 8) (.reg .r13))) 1 24
/-- Walk `w438` from directive 438, `incq %r14`. -/
def S438 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w460` from directive 460, `testq %r12, %r12`; regions 1 at `.load 0 184 8`, 2 at `.load 0 312 8`. -/
def S460 : SState := (((init [5456, 16, 8] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 184 8) 1
    0).withAlias (.load 0 312 8) 2 0
/-- Walk `w479` from directive 479, `.LStack_open_open_60:`; regions 1 at `.bin .add .W64 (.load 0 160 8) (.bin
.shl .W64 (.reg .rdx) (.lit 4))`, 2 at `.bin .add .W64 (.load 0 328 8) (.bin .mul .W64 (.reg .rdx) (.lit 8))`,
3 at `.load 2 0 8`. -/
def S479 : SState := ((((init [5456, 16, 8, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.load 0
    160 8) (.bin .shl .W64 (.reg .rdx) (.lit 4))) 1 0).withAlias (.bin .add .W64 (.load 0 328 8) (.bin .mul .W64 (.reg
    .rdx) (.lit 8))) 2 0).withAlias (.load 2 0 8) 3 0

sym_walk w283 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 283 S283
sym_walk w288 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 288 S288
sym_walk w309 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 309 S309
sym_walk w331 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 331 S331
sym_walk w353 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 353 S353
sym_walk w362 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 362 S362
sym_walk w369 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 369 S369
sym_walk w373 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 373 S373
sym_walk w380 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 380 S380
sym_walk w385 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 385 S385
sym_walk w407 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 407 S407
sym_walk w419 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 419 S419
sym_walk w427 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 427 S427
sym_walk w438 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 438 S438
sym_walk w460 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 460 S460
sym_walk w479 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 479 S479

theorem w283_ok : (keeps w283.S0 [.rax, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w283.S0.reg .rbx == some (.ptr 0 1160) && w283.S0.reg .rcx == some (.load 0 96 8) &&
    w283.S0.reg .rsi == some (.reg .rax) && w283.S0.reg .rdi == some (.ptr 0 1160) &&
    w283.S0.reg .rsp == some (.ptr 0 24) && w283.S0.reg .r14 == some (.ptr 0 224) &&
    loadSym w283.S0.mem 0 24 8 == .retAddr && writesWithin w283.S0 [(0, 24, 32)] &&
    w283.S0.regions == [5456]) = true := by
  decide +kernel

theorem w288_ok : (keeps w288.S0 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w288.S0.reg .rax == some (.bin .add .W64 (.lit 18446744073709551610) (.load 0 120 8)) &&
    w288.S0.reg .rbx == some (.ptr 0 1160) &&
    w288.S0.reg .rcx == some (.bin .sub .W64 (.load 0 1176 8) (.load 0 144 8)) &&
    w288.S0.reg .rsp == some (.ptr 0 32) && w288.S0.reg .r14 == some (.ptr 0 224) &&
    loadSym w288.S0.mem 0 656 8 == .bin .add .W64 (.lit 18446744073709551610) (.load 0 120 8) &&
    loadSym w288.S0.mem 0 168 8 == .load 0 1168 8 && writesWithin w288.S0 [(0, 168, 176), (0, 656, 664)] &&
    w288.S0.regions == [5456] && keeps w288.S1 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w288.S1.reg .rax == some (.bin .add .W64 (.lit 18446744073709551610) (.load 0 120 8)) &&
    w288.S1.reg .rbx == some (.ptr 0 1160) &&
    w288.S1.reg .rcx == some (.bin .sub .W64 (.load 0 1176 8) (.load 0 144 8)) &&
    w288.S1.reg .rdx == some (.load 0 128 8) && w288.S1.reg .rsp == some (.ptr 0 32) &&
    w288.S1.reg .r12 == some (.bin .add .W64 (.load 0 128 8) (.lit 1)) && w288.S1.reg .r14 == some (.ptr 0 224) &&
    loadSym w288.S1.mem 0 656 8 == .bin .add .W64 (.lit 18446744073709551610) (.load 0 120 8) &&
    loadSym w288.S1.mem 0 168 8 == .load 0 1168 8 && writesWithin w288.S1 [(0, 168, 176), (0, 656, 664)] &&
    w288.S1.regions == [5456] && keeps w288.S2 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w288.S2.reg .rax == some (.bin .add .W64 (.lit 18446744073709551610) (.load 0 120 8)) &&
    w288.S2.reg .rbx == some (.ptr 0 1160) &&
    w288.S2.reg .rcx == some (.bin .sub .W64 (.load 0 1176 8) (.load 0 144 8)) &&
    w288.S2.reg .rdx == some (.load 0 128 8) && w288.S2.reg .rsp == some (.ptr 0 32) &&
    w288.S2.reg .r12 == some (.bin .add .W64 (.load 0 128 8) (.lit 1)) && w288.S2.reg .r14 == some (.ptr 0 224) &&
    loadSym w288.S2.mem 0 656 8 == .bin .add .W64 (.lit 18446744073709551610) (.load 0 120 8) &&
    loadSym w288.S2.mem 0 168 8 == .load 0 1168 8 && writesWithin w288.S2 [(0, 168, 176), (0, 656, 664)] &&
    w288.S2.regions == [5456] && keeps w288.S3 [.rbp, .r8, .r9, .r10, .r11] &&
    w288.S3.reg .rax == some (.load 0 328 8) && w288.S3.reg .rbx == some (.lit 8) &&
    w288.S3.reg .rcx == some (.bin .sub .W64 (.load 0 1176 8) (.load 0 144 8)) &&
    w288.S3.reg .rdx == some (.ptr 0 1296) &&
w288.S3.reg .rsi == some (.un .trunc .W32 (.label
      "_RINvNvMCs48I2BCgYXOC_15stable_parallelNtB5_4Task3new4callNCINvB5_8for_eachNCINvB5_11map_c\
        ollectNtNtNtCs0YqWd25m9hN_10stable_pcs10stack_open5basis11ClaimBlocksNCNvB1x_13initial_bas\
        iss_0E0E0EB1B_"
      )) && w288.S3.reg .rdi == some (.bin .add .W64 (.load 0 128 8) (.lit 1)) &&
    w288.S3.reg .rsp == some (.ptr 0 24) && w288.S3.reg .r12 == some (.ptr 0 656) &&
    w288.S3.reg .r13 == some (.load 0 128 8) && w288.S3.reg .r14 == some (.lit 8) &&
    w288.S3.reg .r15 == some (.lit 0) && loadSym w288.S3.mem 0 24 8 == .retAddr &&
    loadSym w288.S3.mem 0 1328 8 == .lit 8 && loadSym w288.S3.mem 0 1320 8 == .ptr 0 656 &&
    loadSym w288.S3.mem 0 1312 8 == .bin .add .W64 (.load 0 128 8) (.lit 1) &&
    loadSym w288.S3.mem 0 1304 8 == .load 0 328 8 && loadSym w288.S3.mem 0 1296 8 == .ptr 0 71 &&
    loadSym w288.S3.mem 0 656 8 == .bin .add .W64 (.lit 18446744073709551610) (.load 0 120 8) &&
    loadSym w288.S3.mem 0 168 8 == .load 0 1168 8 &&
    writesWithin w288.S3 [(0, 24, 32), (0, 168, 176), (0, 656, 664), (0, 1296, 1336)] && w288.S3.regions == [5456] &&
    keeps w288.S4 [.rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w288.S4.reg .rax == some (.bin .mul .W64 (.bin .add .W64 (.load 0 128 8) (.lit 1)) (.lit 8)) &&
    w288.S4.reg .rbx == some (.ptr 0 1160) &&
    w288.S4.reg .rcx == some (.bin .sub .W64 (.load 0 1176 8) (.load 0 144 8)) &&
    w288.S4.reg .rdx == some (.load 0 128 8) && w288.S4.reg .rsi == some (.lit 8) &&
w288.S4.reg .rdi == some (.bin .add .W64 (.bin .mul .W64 (.bin .add .W64 (.load 0 128 8) (.lit 1)) (.lit 8)) (.bin
      .mul .W64 (.bin .mul .W64 (.bin .add .W64 (.load 0 128 8) (.lit 1)) (.lit 8)) (.lit 4))) &&
    w288.S4.reg .rsp == some (.ptr 0 24) && w288.S4.reg .r12 == some (.bin .add .W64 (.load 0 128 8) (.lit 1)) &&
    w288.S4.reg .r14 == some (.lit 8) && loadSym w288.S4.mem 0 24 8 == .retAddr &&
    loadSym w288.S4.mem 0 656 8 == .bin .add .W64 (.lit 18446744073709551610) (.load 0 120 8) &&
    loadSym w288.S4.mem 0 168 8 == .load 0 1168 8 &&
    writesWithin w288.S4 [(0, 24, 32), (0, 168, 176), (0, 656, 664)] && w288.S4.regions == [5456]) = true := by
  decide +kernel

theorem w309_ok : (keeps w309.S0 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w309.S0.reg .rax == some (.load 0 328 8) && w309.S0.reg .rbx == some (.reg .rax) &&
    w309.S0.reg .rdx == some (.ptr 0 1296) &&
w309.S0.reg .rsi == some (.un .trunc .W32 (.label
      "_RINvNvMCs48I2BCgYXOC_15stable_parallelNtB5_4Task3new4callNCINvB5_8for_eachNCINvB5_11map_c\
        ollectNtNtNtCs0YqWd25m9hN_10stable_pcs10stack_open5basis11ClaimBlocksNCNvB1x_13initial_bas\
        iss_0E0E0EB1B_"
      )) && w309.S0.reg .rdi == some (.bin .add .W64 (.load 0 128 8) (.lit 1)) &&
    w309.S0.reg .rsp == some (.ptr 0 24) && w309.S0.reg .r12 == some (.ptr 0 656) &&
    w309.S0.reg .r13 == some (.load 0 128 8) && w309.S0.reg .r15 == some (.reg .r12) &&
    loadSym w309.S0.mem 0 24 8 == .retAddr && loadSym w309.S0.mem 0 1328 8 == .reg .rax &&
    loadSym w309.S0.mem 0 1320 8 == .ptr 0 656 && loadSym w309.S0.mem 0 1312 8 == .reg .r12 &&
    loadSym w309.S0.mem 0 1304 8 == .load 0 328 8 && loadSym w309.S0.mem 0 1296 8 == .ptr 0 71 &&
    writesWithin w309.S0 [(0, 24, 32), (0, 1296, 1336)] && w309.S0.regions == [5456] &&
    keeps w309.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w309.S1.reg .rbx == some (.reg .rax) && w309.S1.reg .rsp == some (.ptr 0 32) &&
    w309.S1.reg .r15 == some (.reg .r12) && w309.S1.mem == [] && w309.S1.regions == [5456]) = true := by
  decide +kernel

theorem w331_ok : (keeps w331.S0 [.rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w331.S0.reg .rax == some (.load 0 656 8) && w331.S0.reg .rbx == some (.bin .shl .W64 (.load 0 144 8) (.lit 7)) &&
    w331.S0.reg .rcx == some (.bin .sub .W32 (.load 0 120 8) (.load 0 656 8)) &&
w331.S0.reg .rdx == some (.bin .add .W64 (.bin .add .W64 (.reg .r13) (.lit 1)) (.bin .shl .W64 (.load 0 144 8) (.lit
      7))) &&
w331.S0.reg .rsi == some (.bin .shl .W64 (.bin .add .W64 (.bin .add .W64 (.reg .r13) (.lit 1)) (.bin .shl .W64 (.load
      0 144 8) (.lit 7))) (.bin .sub .W32 (.load 0 120 8) (.load 0 656 8))) &&
    w331.S0.reg .rdi == some (.ptr 0 592) && w331.S0.reg .rsp == some (.ptr 0 24) &&
    w331.S0.reg .r12 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && loadSym w331.S0.mem 0 24 8 == .retAddr &&
loadSym w331.S0.mem 0 112 8 == .bin .add .W64 (.bin .add .W64 (.reg .r13) (.lit 1)) (.bin .shl .W64 (.load 0 144 8)
      (.lit 7)) && loadSym w331.S0.mem 0 400 8 == .lit 0 && loadSym w331.S0.mem 0 392 8 == .reg .r14 &&
    loadSym w331.S0.mem 0 384 8 == .lit 0 && loadSym w331.S0.mem 0 376 8 == .lit 0 &&
    loadSym w331.S0.mem 0 368 8 == .reg .r14 && loadSym w331.S0.mem 0 360 8 == .lit 0 &&
    loadSym w331.S0.mem 0 352 8 == .bin .add .W64 (.reg .r13) (.lit 1) && loadSym w331.S0.mem 0 344 8 == .reg .rbx &&
    loadSym w331.S0.mem 0 336 8 == .reg .r15 && loadSym w331.S0.mem 0 408 8 == .load 0 656 8 &&
    writesWithin w331.S0 [(0, 24, 32), (0, 112, 120), (0, 336, 416)] && w331.S0.regions == [5456] &&
    keeps w331.S1 [.rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
w331.S1.reg .rax == some (.bin .add .W64 (.load 0 328 8) (.bin .mul .W64 (.bin .add .W64 (.reg .r13) (.lit 1)) (.lit
      8))) && w331.S1.reg .rbx == some (.lit 0) && w331.S1.reg .rcx == some (.lit 0) &&
    w331.S1.reg .rdx == some (.ptr 0 360) && w331.S1.reg .rbp == some (.load 0 328 8) &&
    w331.S1.reg .rsp == some (.ptr 0 32) && w331.S1.reg .r12 == some (.lit 8) &&
loadSym w331.S1.mem 0 40 8 == .bin .add .W64 (.load 0 328 8) (.bin .mul .W64 (.bin .add .W64 (.reg .r13) (.lit 1))
      (.lit 8)) && loadSym w331.S1.mem 0 400 8 == .lit 0 && loadSym w331.S1.mem 0 392 8 == .reg .r14 &&
    loadSym w331.S1.mem 0 384 8 == .lit 0 && loadSym w331.S1.mem 0 376 8 == .lit 0 &&
    loadSym w331.S1.mem 0 368 8 == .reg .r14 && loadSym w331.S1.mem 0 360 8 == .lit 0 &&
    loadSym w331.S1.mem 0 352 8 == .bin .add .W64 (.reg .r13) (.lit 1) && loadSym w331.S1.mem 0 344 8 == .reg .rbx &&
    loadSym w331.S1.mem 0 336 8 == .reg .r15 && loadSym w331.S1.mem 0 408 8 == .load 0 656 8 &&
    writesWithin w331.S1 [(0, 40, 48), (0, 336, 416)] && w331.S1.regions == [5456]) = true := by
  decide +kernel

theorem w353_ok : (csOk w353.S0 && keeps w353.S0 [.r10, .r11] && w353.S0.reg .rax == some (.load 1 0 8) &&
    w353.S0.reg .rcx == some (.load 2 24 8) && w353.S0.reg .rdx == some (.load 2 16 8) &&
    w353.S0.reg .rsi == some (.load 2 8 8) && w353.S0.reg .rdi == some (.ptr 0 720) &&
    w353.S0.reg .rsp == some (.ptr 0 24) && w353.S0.reg .r8 == some (.lit 0) && w353.S0.reg .r9 == some (.lit 6) &&
    loadSym w353.S0.mem 0 24 8 == .retAddr && writesWithin w353.S0 [(0, 24, 32)] &&
    w353.S0.regions == [5456, 8, 32]) = true := by
  decide +kernel

theorem w362_ok : (csOk w362.S0 && keeps w362.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w362.S0.reg .rsp == some (.ptr 0 32) && w362.S0.mem == [] && w362.S0.regions == [5456] &&
    keeps w362.S1 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w362.S1.reg .rdx == some (.lit 1024) && w362.S1.reg .rsi == some (.load 0 728 8) &&
    w362.S1.reg .rdi == some (.ptr 0 1296) && w362.S1.reg .rsp == some (.ptr 0 24) &&
    w362.S1.reg .r15 == some (.load 0 728 8) && loadSym w362.S1.mem 0 24 8 == .retAddr &&
    writesWithin w362.S1 [(0, 24, 32)] && w362.S1.regions == [5456]) = true := by
  decide +kernel

theorem w369_ok : (keeps w369.S0 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w369.S0.reg .rax == some (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.load 0 376 8) (.lit 1048))) &&
    w369.S0.reg .rcx == some (.reg .r12) && w369.S0.reg .rdi == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w369.S0.reg .rbp == some (.bin .add .W64 (.lit 8) (.reg .rbp)) && w369.S0.reg .rsp == some (.ptr 0 32) &&
    w369.S0.reg .r13 == some (.bin .mul .W64 (.load 0 376 8) (.lit 1048)) &&
    w369.S0.reg .r14 == some (.load 0 376 8) && w369.S0.mem == [] && w369.S0.regions == [5456] && csOk w369.S1 &&
    keeps w369.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w369.S1.reg .rdi == some (.reg .r15) &&
    w369.S1.reg .rsp == some (.ptr 0 24) && loadSym w369.S1.mem 0 24 8 == .retAddr &&
    writesWithin w369.S1 [(0, 24, 32)] && w369.S1.regions == [5456]) = true := by
  decide +kernel

theorem w373_ok : (keeps w373.S0 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w373.S0.reg .rax == some (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.load 0 376 8) (.lit 1048))) &&
    w373.S0.reg .rcx == some (.reg .r12) && w373.S0.reg .rdi == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w373.S0.reg .rbp == some (.bin .add .W64 (.lit 8) (.reg .rbp)) && w373.S0.reg .rsp == some (.ptr 0 32) &&
    w373.S0.reg .r13 == some (.bin .mul .W64 (.load 0 376 8) (.lit 1048)) &&
    w373.S0.reg .r14 == some (.load 0 376 8) && w373.S0.mem == [] && w373.S0.regions == [5456]) = true := by
  decide +kernel

theorem w380_ok : (keeps w380.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w380.S0.reg .rdi == some (.lit 8) && w380.S0.reg .rsp == some (.ptr 0 24) &&
    w380.S0.reg .r12 == some (.reg .rdi) && loadSym w380.S0.mem 0 24 8 == .retAddr &&
    writesWithin w380.S0 [(0, 24, 32)] && w380.S0.regions == [5456] &&
    keeps w380.S1 [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w380.S1.reg .rcx == some (.lit 32) && w380.S1.reg .rsp == some (.ptr 0 32) &&
    w380.S1.reg .r15 == some (.reg .rcx) && w380.S1.mem == [] && w380.S1.regions == [5456]) = true := by
  decide +kernel

theorem w385_ok : (csOk w385.S0 && keeps w385.S0 [.rax, .rdi, .r8, .r9, .r10, .r11] &&
    w385.S0.reg .rcx == some (.bin .add .W64 (.reg .r15) (.lit 1048)) &&
w385.S0.reg .rsi == some (.bin .or .W64 (.bin .xor .W64 (.load 2 1240 8) (.load 1 8 8)) (.bin .xor .W64 (.load 1 0 8)
      (.load 2 1232 8))) && w385.S0.reg .rsp == some (.ptr 0 32) && w385.S0.mem == [] &&
    w385.S0.regions == [5456, 16, 1248, 24, 8] &&
    keeps w385.S1 [.rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w385.S1.reg .rax == some (.load 3 8 8) &&
    w385.S1.reg .rbx == some (.reg .rdi) && w385.S1.reg .rcx == some (.bin .add .W64 (.reg .r15) (.lit 1048)) &&
w385.S1.reg .rsi == some (.bin .or .W64 (.bin .xor .W64 (.load 2 1240 8) (.load 1 8 8)) (.bin .xor .W64 (.load 1 0 8)
      (.load 2 1232 8))) && w385.S1.reg .rsp == some (.ptr 0 32) &&
    w385.S1.reg .r14 == some (.bin .add .W64 (.load 3 16 8) (.lit 1)) &&
    loadSym w385.S1.mem 3 16 8 == .bin .add .W64 (.load 3 16 8) (.lit 1) && loadSym w385.S1.mem 4 0 8 == .reg .rbx &&
    writesWithin w385.S1 [(3, 16, 24), (4, 0, 8)] && w385.S1.regions == [5456, 16, 1248, 24, 8] &&
    keeps w385.S2 [.rbp, .r8, .r9, .r10, .r11, .r13, .r15] && w385.S2.reg .rax == some (.load 0 656 8) &&
    w385.S2.reg .rbx == some (.bin .shl .W64 (.load 0 144 8) (.lit 7)) &&
    w385.S2.reg .rcx == some (.bin .sub .W32 (.load 0 120 8) (.load 0 656 8)) &&
w385.S2.reg .rdx == some (.bin .add .W64 (.bin .add .W64 (.load 0 128 8) (.lit 1)) (.bin .shl .W64 (.load 0 144 8)
      (.lit 7))) &&
w385.S2.reg .rsi == some (.bin .shl .W64 (.bin .add .W64 (.bin .add .W64 (.load 0 128 8) (.lit 1)) (.bin .shl .W64
      (.load 0 144 8) (.lit 7))) (.bin .sub .W32 (.load 0 120 8) (.load 0 656 8))) &&
    w385.S2.reg .rdi == some (.ptr 0 592) && w385.S2.reg .rsp == some (.ptr 0 24) &&
    w385.S2.reg .r12 == some (.bin .add .W64 (.load 0 128 8) (.lit 1)) &&
    w385.S2.reg .r14 == some (.bin .add .W64 (.load 3 16 8) (.lit 1)) && loadSym w385.S2.mem 0 24 8 == .retAddr &&
loadSym w385.S2.mem 0 112 8 == .bin .add .W64 (.bin .add .W64 (.load 0 128 8) (.lit 1)) (.bin .shl .W64 (.load 0 144
      8) (.lit 7)) && loadSym w385.S2.mem 3 16 8 == .bin .add .W64 (.load 3 16 8) (.lit 1) &&
    loadSym w385.S2.mem 4 0 8 == .reg .rbx &&
    writesWithin w385.S2 [(0, 24, 32), (0, 112, 120), (3, 16, 24), (4, 0, 8)] &&
    w385.S2.regions == [5456, 16, 1248, 24, 8] && keeps w385.S3 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r15] &&
    w385.S3.reg .rcx == some (.bin .add .W64 (.reg .r15) (.lit 1048)) &&
w385.S3.reg .rsi == some (.bin .or .W64 (.bin .xor .W64 (.load 2 1240 8) (.load 1 8 8)) (.bin .xor .W64 (.load 1 0 8)
      (.load 2 1232 8))) && w385.S3.reg .rdi == some (.reg .r15) && w385.S3.reg .rsp == some (.ptr 0 24) &&
    w385.S3.reg .r12 == some (.reg .rdi) && w385.S3.reg .r13 == some (.reg .r12) &&
    w385.S3.reg .r14 == some (.load 3 16 8) && loadSym w385.S3.mem 0 24 8 == .retAddr &&
    writesWithin w385.S3 [(0, 24, 32)] && w385.S3.regions == [5456, 16, 1248, 24, 8] && csOk w385.S4 &&
    keeps w385.S4 [.rax, .rdi, .r8, .r9, .r10, .r11] &&
    w385.S4.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 16)) &&
w385.S4.reg .rsi == some (.bin .or .W64 (.bin .xor .W64 (.load 2 1240 8) (.load 1 8 8)) (.bin .xor .W64 (.load 1 0 8)
      (.load 2 1232 8))) && w385.S4.reg .rsp == some (.ptr 0 32) && w385.S4.mem == [] &&
    w385.S4.regions == [5456, 16, 1248, 24, 8]) = true := by
  decide +kernel

theorem w407_ok : (keeps w407.S0 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w407.S0.reg .rax == some (.load 1 8 8) && w407.S0.reg .rbx == some (.reg .r12) &&
    w407.S0.reg .rdi == some (.reg .r12) && w407.S0.reg .rsp == some (.ptr 0 32) &&
    w407.S0.reg .r12 == some (.reg .r13) && w407.S0.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    loadSym w407.S0.mem 1 16 8 == .bin .add .W64 (.reg .r14) (.lit 1) && loadSym w407.S0.mem 2 0 8 == .reg .rbx &&
    writesWithin w407.S0 [(1, 16, 24), (2, 0, 8)] && w407.S0.regions == [5456, 24, 8] &&
    keeps w407.S1 [.rbp, .r8, .r9, .r10, .r11, .r13, .r15] && w407.S1.reg .rax == some (.load 0 656 8) &&
    w407.S1.reg .rbx == some (.bin .shl .W64 (.load 0 144 8) (.lit 7)) &&
    w407.S1.reg .rcx == some (.bin .sub .W32 (.load 0 120 8) (.load 0 656 8)) &&
w407.S1.reg .rdx == some (.bin .add .W64 (.bin .add .W64 (.load 0 128 8) (.lit 1)) (.bin .shl .W64 (.load 0 144 8)
      (.lit 7))) &&
w407.S1.reg .rsi == some (.bin .shl .W64 (.bin .add .W64 (.bin .add .W64 (.load 0 128 8) (.lit 1)) (.bin .shl .W64
      (.load 0 144 8) (.lit 7))) (.bin .sub .W32 (.load 0 120 8) (.load 0 656 8))) &&
    w407.S1.reg .rdi == some (.ptr 0 592) && w407.S1.reg .rsp == some (.ptr 0 24) &&
    w407.S1.reg .r12 == some (.bin .add .W64 (.load 0 128 8) (.lit 1)) &&
    w407.S1.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && loadSym w407.S1.mem 0 24 8 == .retAddr &&
loadSym w407.S1.mem 0 112 8 == .bin .add .W64 (.bin .add .W64 (.load 0 128 8) (.lit 1)) (.bin .shl .W64 (.load 0 144
      8) (.lit 7)) && loadSym w407.S1.mem 1 16 8 == .bin .add .W64 (.reg .r14) (.lit 1) &&
    loadSym w407.S1.mem 2 0 8 == .reg .rbx &&
    writesWithin w407.S1 [(0, 24, 32), (0, 112, 120), (1, 16, 24), (2, 0, 8)] &&
    w407.S1.regions == [5456, 24, 8]) = true := by
  decide +kernel

theorem w419_ok : (csOk w419.S0 && keeps w419.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w419.S0.reg .rsp == some (.ptr 0 32) && w419.S0.mem == [] && w419.S0.regions == [5456, 8, 32] &&
    keeps w419.S1 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] && w419.S1.reg .rax == some (.lit 1) &&
    w419.S1.reg .rbx == some (.load 0 368 8) && w419.S1.reg .rdx == some (.lit 1024) &&
    w419.S1.reg .rsi == some (.ptr 0 1296) &&
    w419.S1.reg .rdi == some (.bin .add .W64 (.lit 24) (.bin .add .W64 (.load 0 368 8) (.reg .r13))) &&
    w419.S1.reg .rsp == some (.ptr 0 24) && w419.S1.reg .r15 == some (.reg .rax) &&
    loadSym w419.S1.mem 0 24 8 == .retAddr && loadSym w419.S1.mem 2 16 8 == .lit 1 &&
    loadSym w419.S1.mem 2 8 8 == .reg .rax && loadSym w419.S1.mem 2 0 8 == .lit 1 &&
    loadSym w419.S1.mem 1 0 8 == .reg .rbx && writesWithin w419.S1 [(0, 24, 32), (1, 0, 8), (2, 0, 24)] &&
    w419.S1.regions == [5456, 8, 32] &&
    keeps w419.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w419.S2.reg .rdi == some (.ptr 0 360) && w419.S2.reg .rsp == some (.ptr 0 24) &&
    w419.S2.reg .r15 == some (.reg .rax) && loadSym w419.S2.mem 0 24 8 == .retAddr &&
    loadSym w419.S2.mem 1 0 8 == .reg .rbx && writesWithin w419.S2 [(0, 24, 32), (1, 0, 8)] &&
    w419.S2.regions == [5456, 8, 32]) = true := by
  decide +kernel

theorem w427_ok : (keeps w427.S0 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w427.S0.reg .rax == some (.lit 1) && w427.S0.reg .rbx == some (.load 0 368 8) &&
    w427.S0.reg .rdx == some (.lit 1024) && w427.S0.reg .rsi == some (.ptr 0 1296) &&
    w427.S0.reg .rdi == some (.bin .add .W64 (.lit 24) (.bin .add .W64 (.load 0 368 8) (.reg .r13))) &&
    w427.S0.reg .rsp == some (.ptr 0 24) && loadSym w427.S0.mem 0 24 8 == .retAddr &&
    loadSym w427.S0.mem 1 16 8 == .lit 1 && loadSym w427.S0.mem 1 8 8 == .reg .r15 &&
    loadSym w427.S0.mem 1 0 8 == .lit 1 && writesWithin w427.S0 [(0, 24, 32), (1, 0, 24)] &&
    w427.S0.regions == [5456, 32]) = true := by
  decide +kernel

theorem w438_ok : (keeps w438.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w438.S0.reg .rbx == some (.reg .r12) && w438.S0.reg .rdi == some (.reg .r12) &&
    w438.S0.reg .rsp == some (.ptr 0 32) && w438.S0.reg .r12 == some (.reg .rbx) &&
    w438.S0.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    loadSym w438.S0.mem 0 376 8 == .bin .add .W64 (.reg .r14) (.lit 1) && writesWithin w438.S0 [(0, 376, 384)] &&
    w438.S0.regions == [5456] && keeps w438.S1 [.rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w438.S1.reg .rax == some (.load 0 656 8) && w438.S1.reg .rbx == some (.bin .shl .W64 (.load 0 144 8) (.lit 7)) &&
    w438.S1.reg .rcx == some (.bin .sub .W32 (.load 0 120 8) (.load 0 656 8)) &&
w438.S1.reg .rdx == some (.bin .add .W64 (.bin .add .W64 (.load 0 128 8) (.lit 1)) (.bin .shl .W64 (.load 0 144 8)
      (.lit 7))) &&
w438.S1.reg .rsi == some (.bin .shl .W64 (.bin .add .W64 (.bin .add .W64 (.load 0 128 8) (.lit 1)) (.bin .shl .W64
      (.load 0 144 8) (.lit 7))) (.bin .sub .W32 (.load 0 120 8) (.load 0 656 8))) &&
    w438.S1.reg .rdi == some (.ptr 0 592) && w438.S1.reg .rsp == some (.ptr 0 24) &&
    w438.S1.reg .r12 == some (.bin .add .W64 (.load 0 128 8) (.lit 1)) &&
    w438.S1.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && loadSym w438.S1.mem 0 24 8 == .retAddr &&
loadSym w438.S1.mem 0 112 8 == .bin .add .W64 (.bin .add .W64 (.load 0 128 8) (.lit 1)) (.bin .shl .W64 (.load 0 144
      8) (.lit 7)) && loadSym w438.S1.mem 0 376 8 == .bin .add .W64 (.reg .r14) (.lit 1) &&
    writesWithin w438.S1 [(0, 24, 32), (0, 112, 120), (0, 376, 384)] && w438.S1.regions == [5456]) = true := by
  decide +kernel

theorem w460_ok : (keeps w460.S0 [.rbx, .rbp, .r10, .r11, .r12, .r13, .r15] &&
    w460.S0.reg .rax == some (.load 0 408 8) && w460.S0.reg .rcx == some (.load 0 352 8) &&
    w460.S0.reg .rdx == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) &&
    w460.S0.reg .rsi == some (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)) &&
w460.S0.reg .rdi == some (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32
      (.load 0 408 8)) (.lit 63))) (.lit 1152921504606846976)) (.lit 1)) && w460.S0.reg .rsp == some (.ptr 0 32) &&
    w460.S0.reg .r8 == some (.load 0 192 8) && w460.S0.reg .r9 == some (.load 0 608 8) &&
    w460.S0.reg .r14 == some (.load 0 400 8) && loadSym w460.S0.mem 0 1144 8 == .load 0 600 8 &&
    loadSym w460.S0.mem 0 1136 8 == .load 0 592 8 && loadSym w460.S0.mem 0 1208 8 == .load 0 384 8 &&
    loadSym w460.S0.mem 0 1200 8 == .load 0 376 8 && loadSym w460.S0.mem 0 1192 8 == .load 0 368 8 &&
    loadSym w460.S0.mem 0 1184 8 == .load 0 360 8 && loadSym w460.S0.mem 0 1216 8 == .load 0 392 8 &&
    loadSym w460.S0.mem 0 1128 8 == .load 0 344 8 && loadSym w460.S0.mem 0 1120 8 == .load 0 336 8 &&
    writesWithin w460.S0 [(0, 1120, 1152), (0, 1184, 1224)] && w460.S0.regions == [5456, 16, 8] &&
    keeps w460.S1 [.rbx, .rbp, .r10, .r11, .r12, .r13, .r15] && w460.S1.reg .rax == some (.load 0 408 8) &&
    w460.S1.reg .rcx == some (.load 0 352 8) &&
    w460.S1.reg .rdx == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) &&
w460.S1.reg .rsi == some (.bin .shr .W64 (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)))
      &&
w460.S1.reg .rdi == some (.bin .mul .W64 (.bin .add .W64 (.load 0 352 8) (.bin .shl .W64 (.load 0 400 8) (.lit 7)))
      (.bin .shr .W64 (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)))) &&
    w460.S1.reg .rsp == some (.ptr 0 32) && w460.S1.reg .r8 == some (.load 0 192 8) &&
    w460.S1.reg .r9 == some (.load 0 608 8) && w460.S1.reg .r14 == some (.load 0 400 8) &&
    loadSym w460.S1.mem 0 1144 8 == .load 0 600 8 && loadSym w460.S1.mem 0 1136 8 == .load 0 592 8 &&
    loadSym w460.S1.mem 0 1208 8 == .load 0 384 8 && loadSym w460.S1.mem 0 1200 8 == .load 0 376 8 &&
    loadSym w460.S1.mem 0 1192 8 == .load 0 368 8 && loadSym w460.S1.mem 0 1184 8 == .load 0 360 8 &&
    loadSym w460.S1.mem 0 1216 8 == .load 0 392 8 && loadSym w460.S1.mem 0 1128 8 == .load 0 344 8 &&
    loadSym w460.S1.mem 0 1120 8 == .load 0 336 8 && writesWithin w460.S1 [(0, 1120, 1152), (0, 1184, 1224)] &&
    w460.S1.regions == [5456, 16, 8] && keeps w460.S2 [.rbx, .rbp, .r10, .r11, .r12, .r13, .r15] &&
    w460.S2.reg .rax == some (.lit 0) && w460.S2.reg .rcx == some (.lit 8) &&
    w460.S2.reg .rdx == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) &&
w460.S2.reg .rsi == some (.bin .shr .W64 (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)))
      &&
w460.S2.reg .rdi == some (.bin .mul .W64 (.bin .add .W64 (.load 0 352 8) (.bin .shl .W64 (.load 0 400 8) (.lit 7)))
      (.bin .shr .W64 (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)))) &&
    w460.S2.reg .rsp == some (.ptr 0 32) && w460.S2.reg .r8 == some (.load 0 192 8) &&
    w460.S2.reg .r9 == some (.load 0 608 8) && w460.S2.reg .r14 == some (.load 0 400 8) &&
    loadSym w460.S2.mem 0 864 8 == .lit 0 && loadSym w460.S2.mem 0 856 8 == .lit 8 &&
    loadSym w460.S2.mem 0 848 8 == .lit 0 && loadSym w460.S2.mem 0 840 8 == .lit 0 &&
    loadSym w460.S2.mem 0 832 8 == .lit 8 && loadSym w460.S2.mem 0 824 8 == .lit 0 &&
loadSym w460.S2.mem 0 904 8 == .bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)) &&
    loadSym w460.S2.mem 0 896 8 == .load 0 192 8 && loadSym w460.S2.mem 0 888 8 == .load 1 8 8 &&
    loadSym w460.S2.mem 0 880 8 == .load 1 0 8 && loadSym w460.S2.mem 0 872 8 == .lit 18446744073709551615 &&
    loadSym w460.S2.mem 0 816 8 == .load 0 608 8 && loadSym w460.S2.mem 0 808 8 == .load 0 600 8 &&
    loadSym w460.S2.mem 0 800 8 == .load 0 592 8 && loadSym w460.S2.mem 0 792 8 == .load 0 408 8 &&
    loadSym w460.S2.mem 0 784 8 == .load 0 400 8 && loadSym w460.S2.mem 0 776 8 == .load 0 392 8 &&
    loadSym w460.S2.mem 0 768 8 == .load 0 384 8 && loadSym w460.S2.mem 0 760 8 == .load 0 376 8 &&
    loadSym w460.S2.mem 0 752 8 == .load 0 368 8 && loadSym w460.S2.mem 0 744 8 == .load 0 360 8 &&
    loadSym w460.S2.mem 0 736 8 == .load 0 352 8 && loadSym w460.S2.mem 0 728 8 == .load 0 344 8 &&
    loadSym w460.S2.mem 0 720 8 == .load 0 336 8 && loadSym w460.S2.mem 0 1144 8 == .load 0 600 8 &&
    loadSym w460.S2.mem 0 1136 8 == .load 0 592 8 && loadSym w460.S2.mem 0 1208 8 == .load 0 384 8 &&
    loadSym w460.S2.mem 0 1200 8 == .load 0 376 8 && loadSym w460.S2.mem 0 1192 8 == .load 0 368 8 &&
    loadSym w460.S2.mem 0 1184 8 == .load 0 360 8 && loadSym w460.S2.mem 0 1216 8 == .load 0 392 8 &&
    loadSym w460.S2.mem 0 1128 8 == .load 0 344 8 && loadSym w460.S2.mem 0 1120 8 == .load 0 336 8 &&
    writesWithin w460.S2 [(0, 720, 912), (0, 1120, 1152), (0, 1184, 1224)] && w460.S2.regions == [5456, 16, 8] &&
    keeps w460.S3 [.rbx, .rbp, .r10, .r11, .r12, .r13, .r15] && w460.S3.reg .rax == some (.load 2 0 8) &&
    w460.S3.reg .rcx == some (.lit 8) && w460.S3.reg .rdx == some (.lit 192) &&
    w460.S3.reg .rsi == some (.ptr 0 720) && w460.S3.reg .rdi == some (.ptr 0 336) &&
    w460.S3.reg .rsp == some (.ptr 0 24) && w460.S3.reg .r8 == some (.load 0 192 8) &&
    w460.S3.reg .r9 == some (.load 0 608 8) && w460.S3.reg .r14 == some (.load 0 400 8) &&
    loadSym w460.S3.mem 0 24 8 == .retAddr && loadSym w460.S3.mem 0 192 8 == .load 2 0 8 &&
    loadSym w460.S3.mem 0 864 8 == .lit 0 && loadSym w460.S3.mem 0 856 8 == .lit 8 &&
    loadSym w460.S3.mem 0 848 8 == .lit 0 && loadSym w460.S3.mem 0 840 8 == .lit 0 &&
    loadSym w460.S3.mem 0 832 8 == .lit 8 && loadSym w460.S3.mem 0 824 8 == .lit 0 &&
loadSym w460.S3.mem 0 904 8 == .bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)) &&
    loadSym w460.S3.mem 0 896 8 == .load 0 192 8 && loadSym w460.S3.mem 0 888 8 == .load 1 8 8 &&
    loadSym w460.S3.mem 0 880 8 == .load 1 0 8 && loadSym w460.S3.mem 0 872 8 == .lit 18446744073709551615 &&
    loadSym w460.S3.mem 0 816 8 == .load 0 608 8 && loadSym w460.S3.mem 0 808 8 == .load 0 600 8 &&
    loadSym w460.S3.mem 0 800 8 == .load 0 592 8 && loadSym w460.S3.mem 0 792 8 == .load 0 408 8 &&
    loadSym w460.S3.mem 0 784 8 == .load 0 400 8 && loadSym w460.S3.mem 0 776 8 == .load 0 392 8 &&
    loadSym w460.S3.mem 0 768 8 == .load 0 384 8 && loadSym w460.S3.mem 0 760 8 == .load 0 376 8 &&
    loadSym w460.S3.mem 0 752 8 == .load 0 368 8 && loadSym w460.S3.mem 0 744 8 == .load 0 360 8 &&
    loadSym w460.S3.mem 0 736 8 == .load 0 352 8 && loadSym w460.S3.mem 0 728 8 == .load 0 344 8 &&
    loadSym w460.S3.mem 0 720 8 == .load 0 336 8 && loadSym w460.S3.mem 0 1144 8 == .load 0 600 8 &&
    loadSym w460.S3.mem 0 1136 8 == .load 0 592 8 && loadSym w460.S3.mem 0 1208 8 == .load 0 384 8 &&
    loadSym w460.S3.mem 0 1200 8 == .load 0 376 8 && loadSym w460.S3.mem 0 1192 8 == .load 0 368 8 &&
    loadSym w460.S3.mem 0 1184 8 == .load 0 360 8 && loadSym w460.S3.mem 0 1216 8 == .load 0 392 8 &&
    loadSym w460.S3.mem 0 1128 8 == .load 0 344 8 && loadSym w460.S3.mem 0 1120 8 == .load 0 336 8 &&
    writesWithin w460.S3 [(0, 24, 32), (0, 192, 200), (0, 720, 912), (0, 1120, 1152), (0, 1184, 1224)] &&
    w460.S3.regions == [5456, 16, 8] && keeps w460.S4 [.rbx, .rbp, .r10, .r11, .r13] &&
    w460.S4.reg .rax == some (.load 2 0 8) && w460.S4.reg .rcx == some (.lit 8) &&
    w460.S4.reg .rdx == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63))) &&
w460.S4.reg .rsi == some (.bin .shr .W64 (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)))
      &&
w460.S4.reg .rdi == some (.bin .mul .W64 (.bin .add .W64 (.load 0 352 8) (.bin .shl .W64 (.load 0 400 8) (.lit 7)))
      (.bin .shr .W64 (.load 0 192 8) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)))) &&
    w460.S4.reg .rsp == some (.ptr 0 32) && w460.S4.reg .r8 == some (.load 0 192 8) &&
    w460.S4.reg .r9 == some (.load 0 608 8) && w460.S4.reg .r12 == some (.ptr 0 336) &&
    w460.S4.reg .r14 == some (.ptr 0 872) && w460.S4.reg .r15 == some (.lit 0) &&
    loadSym w460.S4.mem 0 192 8 == .load 2 0 8 && loadSym w460.S4.mem 0 864 8 == .lit 0 &&
    loadSym w460.S4.mem 0 856 8 == .lit 8 && loadSym w460.S4.mem 0 848 8 == .lit 0 &&
    loadSym w460.S4.mem 0 840 8 == .lit 0 && loadSym w460.S4.mem 0 832 8 == .lit 8 &&
    loadSym w460.S4.mem 0 824 8 == .lit 0 &&
loadSym w460.S4.mem 0 904 8 == .bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.load 0 408 8)) (.lit 63)) &&
    loadSym w460.S4.mem 0 896 8 == .load 0 192 8 && loadSym w460.S4.mem 0 888 8 == .load 1 8 8 &&
    loadSym w460.S4.mem 0 880 8 == .load 1 0 8 && loadSym w460.S4.mem 0 872 8 == .lit 18446744073709551615 &&
    loadSym w460.S4.mem 0 816 8 == .load 0 608 8 && loadSym w460.S4.mem 0 808 8 == .load 0 600 8 &&
    loadSym w460.S4.mem 0 800 8 == .load 0 592 8 && loadSym w460.S4.mem 0 792 8 == .load 0 408 8 &&
    loadSym w460.S4.mem 0 784 8 == .load 0 400 8 && loadSym w460.S4.mem 0 776 8 == .load 0 392 8 &&
    loadSym w460.S4.mem 0 768 8 == .load 0 384 8 && loadSym w460.S4.mem 0 760 8 == .load 0 376 8 &&
    loadSym w460.S4.mem 0 752 8 == .load 0 368 8 && loadSym w460.S4.mem 0 744 8 == .load 0 360 8 &&
    loadSym w460.S4.mem 0 736 8 == .load 0 352 8 && loadSym w460.S4.mem 0 728 8 == .load 0 344 8 &&
    loadSym w460.S4.mem 0 720 8 == .load 0 336 8 && loadSym w460.S4.mem 0 1144 8 == .load 0 600 8 &&
    loadSym w460.S4.mem 0 1136 8 == .load 0 592 8 && loadSym w460.S4.mem 0 1208 8 == .load 0 384 8 &&
    loadSym w460.S4.mem 0 1200 8 == .load 0 376 8 && loadSym w460.S4.mem 0 1192 8 == .load 0 368 8 &&
    loadSym w460.S4.mem 0 1184 8 == .load 0 360 8 && loadSym w460.S4.mem 0 1216 8 == .load 0 392 8 &&
    loadSym w460.S4.mem 0 1128 8 == .load 0 344 8 && loadSym w460.S4.mem 0 1120 8 == .load 0 336 8 &&
    writesWithin w460.S4 [(0, 192, 200), (0, 720, 912), (0, 1120, 1152), (0, 1184, 1224)] &&
    w460.S4.regions == [5456, 16, 8] &&
    keeps w460.S5 [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w460.S5.reg .rax == some (.load 0 608 8) && w460.S5.reg .rdx == some (.lit 0) &&
    w460.S5.reg .rsp == some (.ptr 0 32) && w460.S5.reg .r13 == some (.ptr 0 720) &&
    w460.S5.reg .r15 == some (.load 0 152 8) && loadSym w460.S5.mem 0 80 8 == .load 0 608 8 &&
    loadSym w460.S5.mem 0 96 8 == .load 0 600 8 && writesWithin w460.S5 [(0, 80, 88), (0, 96, 104)] &&
    w460.S5.regions == [5456, 16, 8] &&
    keeps w460.S6 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w460.S6.reg .rax == some (.load 0 128 8) &&
    w460.S6.reg .rbx == some (.un .not .W64 (.bin .add .W64 (.load 0 128 8) (.reg .rbx))) &&
    w460.S6.reg .rcx == some (.bin .shl .W64 (.load 0 112 8) (.lit 4)) && w460.S6.reg .rdx == some (.lit 0) &&
    w460.S6.reg .rsp == some (.ptr 0 32) &&
    loadSym w460.S6.mem 0 80 8 == .un .not .W64 (.bin .add .W64 (.load 0 128 8) (.reg .rbx)) &&
    loadSym w460.S6.mem 0 48 8 == .bin .shl .W64 (.load 0 112 8) (.lit 4) &&
    loadSym w460.S6.mem 0 96 8 == .bin .add .W64 (.lit 8) (.load 0 600 8) &&
    loadSym w460.S6.mem 0 56 8 == .load 0 608 8 &&
    loadSym w460.S6.mem 0 160 8 == .bin .add .W64 (.load 0 168 8) (.bin .shl .W64 (.load 0 144 8) (.lit 4)) &&
    writesWithin w460.S6 [(0, 48, 64), (0, 80, 88), (0, 96, 104), (0, 160, 168)] &&
    w460.S6.regions == [5456, 16, 8]) = true := by
  decide +kernel

theorem w479_ok : (keeps w479.S0 [.rbx, .rbp, .r10, .r11, .r12, .r13, .r14] &&
    w479.S0.reg .rax == some (.load 2 0 8) && w479.S0.reg .rcx == some (.load 3 24 8) &&
    w479.S0.reg .rdx == some (.load 3 16 8) && w479.S0.reg .rsi == some (.load 3 8 8) &&
    w479.S0.reg .rdi == some (.ptr 0 720) && w479.S0.reg .rsp == some (.ptr 0 24) &&
    w479.S0.reg .r8 == some (.load 0 656 8) && w479.S0.reg .r9 == some (.load 0 120 8) &&
    w479.S0.reg .r15 == some (.load 1 8 8) && loadSym w479.S0.mem 0 24 8 == .retAddr &&
    loadSym w479.S0.mem 0 88 8 == .reg .rdx && loadSym w479.S0.mem 0 40 8 == .load 1 0 8 &&
    writesWithin w479.S0 [(0, 24, 32), (0, 40, 48), (0, 88, 96)] &&
    w479.S0.regions == [5456, 16, 8, 32]) = true := by
  decide +kernel

end

end X86.Pilot.StackOpenWalksW1
