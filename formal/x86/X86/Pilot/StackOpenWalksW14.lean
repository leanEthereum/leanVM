module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym

/-!
# `stack_open::open`: the walks from directives 2298 to 2434

From `scripts/walkgen.py Stack_open_open` (its draft's walks starting in this range, the cuts of the whole function).
Region 0 is the stack, 5456 bytes up to the return address's end (the body's RSP, `B m`, at 32), each walk's decided
check (`wI_ok`) its leaves' registers, writes and regions.
-/

namespace X86.Pilot.StackOpenWalksW14

open X86.Sym X86.Code.F.Stack_open_open

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w2298` from directive 2298, `movq %r13, %rcx`. -/
def S2298 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w2324` from directive 2324, `movq %r13, 320(%rsp)`. -/
def S2324 : SState := (init [5456] [(.r12, .ptr 0 1296), (.r14, .ptr 0 1048), (.rsp, .ptr 0 32), (.rbp, .ptr 0
    376)]).withAlign 0 4
/-- Walk `w2346` from directive 2346, `movq 320(%rsp), %rbx`. -/
def S2346 : SState := (init [5456] [(.r12, .ptr 0 1296), (.r14, .ptr 0 1048), (.rsp, .ptr 0 32), (.rbp, .ptr 0
    376)]).withAlign 0 4
/-- Walk `w2353` from directive 2353, `.LStack_open_open_293:`; regions 1 at `.reg .r14` -32. -/
def S2353 : SState := ((init [5456, 40] [(.r12, .ptr 0 1296), (.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0
    4).withAlias (.reg .r14) 1 32
/-- Walk `w2358` from directive 2358, `movq 8(%rsp), %rax`; regions 1 at `.reg .r14` -8. -/
def S2358 : SState := ((init [5456, 16] [(.r12, .ptr 0 1296), (.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0
    4).withAlias (.reg .r14) 1 8
/-- Walk `w2364` from directive 2364, `movq 8(%rsp), %rax`. -/
def S2364 : SState := (init [5456] [(.r12, .ptr 0 1296), (.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w2374` from directive 2374, `movq 8(%rsp), %rax`. -/
def S2374 : SState := (init [5456] [(.r12, .ptr 0 1296), (.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w2381` from directive 2381, `movq 8(%rsp), %rax`. -/
def S2381 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w2387` from directive 2387, `movq 8(%rsp), %rax`. -/
def S2387 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w2394` from directive 2394, `.LStack_open_open_306:`. -/
def S2394 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w2402` from directive 2402, `cmpq $0, 48(%rsp)`. -/
def S2402 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w2406` from directive 2406, `.LStack_open_open_206:`. -/
def S2406 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w2411` from directive 2411, `jmp .LStack_open_open_316`. -/
def S2411 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w2434` from directive 2434, `addq $16, %rsp`. -/
def S2434 : SState := (init [5456] [(.rbx, .ptr 0 1296), (.rsp, .ptr 0 16), (.rbp, .ptr 0 376)]).withAlign 0 4

sym_walk w2298 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2298 S2298
sym_walk w2324 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2324 S2324
sym_walk w2346 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2346 S2346
sym_walk w2353 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2353 S2353
sym_walk w2358 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2358 S2358
sym_walk w2364 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2364 S2364
sym_walk w2374 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2374 S2374
sym_walk w2381 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2381 S2381
sym_walk w2387 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2387 S2387
sym_walk w2394 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2394 S2394
sym_walk w2402 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2402 S2402
sym_walk w2406 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2406 S2406
sym_walk w2411 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2411 S2411
sym_walk w2434 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2434 S2434

theorem w2298_ok : (keeps w2298.S0 [.rax, .rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2298.S0.reg .rcx == some (.reg .r13) && w2298.S0.reg .rbp == some (.ptr 0 376) &&
    w2298.S0.reg .rsp == some (.ptr 0 32) && w2298.S0.mem == [] && w2298.S0.regions == [5456] &&
    keeps w2298.S1 [.rax, .rbx, .r8, .r9, .r10, .r11, .r13, .r15] && w2298.S1.reg .rcx == some (.load 0 56 8) &&
    w2298.S1.reg .rdx == some (.ptr 0 1296) &&
w2298.S1.reg .rsi == some (.un .trunc .W32 (.label
      "_RINvNvMCs48I2BCgYXOC_15stable_parallelNtB5_4Task3new4callNCINvB5_8for_eachNCINvB5_11map_c\
        ollectTINtNtCsaWpKMZoDXGk_5alloc3vec3VecNtNtNtCskB3gjX9qNab_17stable_primitives5field6gf2_\
        643F64EIB1x_NtNtB27_8gf2_64x24F128EENCNvNtCs0YqWd25m9hN_10stable_pcs11whir_induce12induce_\
        basis0E0E0EB3x_"
      )) && w2298.S1.reg .rdi == some (.reg .r13) && w2298.S1.reg .rbp == some (.ptr 0 376) &&
    w2298.S1.reg .rsp == some (.ptr 0 24) && w2298.S1.reg .r12 == some (.ptr 0 1296) &&
    w2298.S1.reg .r14 == some (.ptr 0 1048) && loadSym w2298.S1.mem 0 24 8 == .retAddr &&
    loadSym w2298.S1.mem 0 1344 8 == .reg .rax && loadSym w2298.S1.mem 0 1336 8 == .reg .r13 &&
    loadSym w2298.S1.mem 0 1328 8 == .bin .add .W64 (.reg .r15) (.lit 32) &&
    loadSym w2298.S1.mem 0 1320 8 == .ptr 0 1048 && loadSym w2298.S1.mem 0 1312 8 == .reg .r13 &&
    loadSym w2298.S1.mem 0 1304 8 == .load 0 56 8 && loadSym w2298.S1.mem 0 1296 8 == .ptr 0 920 &&
    loadSym w2298.S1.mem 0 344 8 == .reg .rax && loadSym w2298.S1.mem 0 336 8 == .reg .r13 &&
    writesWithin w2298.S1 [(0, 24, 32), (0, 336, 352), (0, 1296, 1352)] && w2298.S1.regions == [5456]) = true := by
  decide +kernel

theorem w2324_ok : (keeps w2324.S0 [.rbx, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w2324.S0.reg .rax == some (.load 0 96 8) &&
w2324.S0.reg .rcx == some (.bin .shl .W64 (.lit 1) (.bin .merge .W8 (.reg .rax) (.un .trunc .W8 (.load 0 1048 1)))) &&
    w2324.S0.reg .rdx == some (.ptr 0 1296) &&
w2324.S0.reg .rsi == some (.un .trunc .W32 (.label
      "_RINvNvMCs48I2BCgYXOC_15stable_parallelNtB5_4Task3new4callNCINvB5_8for_eachNCINvB5_10chunk\
        s_mutNtNtNtCskB3gjX9qNab_17stable_primitives5field8gf2_64x24F128NCNvNtCs0YqWd25m9hN_10stab\
        le_pcs11whir_induce12induce_basiss_0E0E0EB2x_"
      )) && w2324.S0.reg .rbp == some (.ptr 0 376) && w2324.S0.reg .rsp == some (.ptr 0 24) &&
    w2324.S0.reg .r12 == some (.ptr 0 1296) && w2324.S0.reg .r14 == some (.ptr 0 1048) &&
    loadSym w2324.S0.mem 0 24 8 == .retAddr && loadSym w2324.S0.mem 0 1352 8 == .reg .rbx &&
loadSym w2324.S0.mem 0 1344 8 == .bin .shl .W64 (.lit 1) (.bin .merge .W8 (.reg .rax) (.un .trunc .W8 (.load 0 1048
      1))) && loadSym w2324.S0.mem 0 1336 8 == .load 0 96 8 && loadSym w2324.S0.mem 0 1328 8 == .ptr 0 336 &&
    loadSym w2324.S0.mem 0 1320 8 == .ptr 0 1048 && loadSym w2324.S0.mem 0 1312 8 == .reg .rbx &&
    loadSym w2324.S0.mem 0 1304 8 == .load 0 168 8 && loadSym w2324.S0.mem 0 1296 8 == .ptr 0 592 &&
    loadSym w2324.S0.mem 0 352 8 == .reg .r13 &&
    writesWithin w2324.S0 [(0, 24, 32), (0, 352, 360), (0, 1296, 1368)] && w2324.S0.regions == [5456]) = true := by
  decide +kernel

theorem w2346_ok : (keeps w2346.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w2346.S0.reg .rax == some (.load 0 216 8) && w2346.S0.reg .rbx == some (.load 0 216 8) &&
    w2346.S0.reg .rbp == some (.ptr 0 376) && w2346.S0.reg .rsp == some (.ptr 0 32) &&
    w2346.S0.reg .r12 == some (.load 0 120 8) && w2346.S0.reg .r13 == some (.lit 9223372036854775800) &&
    w2346.S0.reg .r14 == some (.ptr 0 1048) && w2346.S0.reg .r15 == some (.load 0 136 8) &&
    loadSym w2346.S0.mem 0 144 8 == .load 0 120 8 && writesWithin w2346.S0 [(0, 144, 152)] &&
    w2346.S0.regions == [5456] && keeps w2346.S1 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w2346.S1.reg .rax == some (.load 0 216 8) && w2346.S1.reg .rbx == some (.load 0 216 8) &&
    w2346.S1.reg .rdi == some (.ptr 0 656) && w2346.S1.reg .rbp == some (.ptr 0 376) &&
    w2346.S1.reg .rsp == some (.ptr 0 24) && w2346.S1.reg .r12 == some (.load 0 120 8) &&
    w2346.S1.reg .r13 == some (.lit 9223372036854775800) && w2346.S1.reg .r14 == some (.ptr 0 1048) &&
    w2346.S1.reg .r15 == some (.load 0 136 8) && loadSym w2346.S1.mem 0 24 8 == .retAddr &&
    loadSym w2346.S1.mem 0 144 8 == .load 0 120 8 && writesWithin w2346.S1 [(0, 24, 32), (0, 144, 152)] &&
    w2346.S1.regions == [5456] && keeps w2346.S2 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w2346.S2.reg .rax == some (.load 0 40 8) && w2346.S2.reg .rbx == some (.load 0 352 8) &&
    w2346.S2.reg .rdi == some (.load 0 56 8) && w2346.S2.reg .rbp == some (.ptr 0 376) &&
    w2346.S2.reg .rsp == some (.ptr 0 24) && w2346.S2.reg .r12 == some (.load 0 120 8) &&
    w2346.S2.reg .r13 == some (.lit 9223372036854775800) && w2346.S2.reg .r14 == some (.ptr 0 1048) &&
    w2346.S2.reg .r15 == some (.load 0 136 8) && loadSym w2346.S2.mem 0 24 8 == .retAddr &&
    writesWithin w2346.S2 [(0, 24, 32)] && w2346.S2.regions == [5456] &&
    keeps w2346.S3 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r15] && w2346.S3.reg .rax == some (.load 0 40 8) &&
    w2346.S3.reg .rbx == some (.load 0 352 8) && w2346.S3.reg .rdi == some (.load 0 168 8) &&
    w2346.S3.reg .rbp == some (.ptr 0 376) && w2346.S3.reg .rsp == some (.ptr 0 24) &&
    w2346.S3.reg .r12 == some (.load 0 120 8) && w2346.S3.reg .r13 == some (.lit 9223372036854775800) &&
    w2346.S3.reg .r14 == some (.ptr 0 1048) && loadSym w2346.S3.mem 0 24 8 == .retAddr &&
    writesWithin w2346.S3 [(0, 24, 32)] && w2346.S3.regions == [5456] &&
    keeps w2346.S4 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r15] && w2346.S4.reg .rax == some (.load 0 40 8) &&
    w2346.S4.reg .rbx == some (.load 0 352 8) && w2346.S4.reg .rdi == some (.reg .r15) &&
    w2346.S4.reg .rbp == some (.ptr 0 376) && w2346.S4.reg .rsp == some (.ptr 0 24) &&
    w2346.S4.reg .r12 == some (.load 0 120 8) && w2346.S4.reg .r13 == some (.lit 9223372036854775800) &&
    w2346.S4.reg .r14 == some (.ptr 0 1048) && loadSym w2346.S4.mem 0 24 8 == .retAddr &&
    writesWithin w2346.S4 [(0, 24, 32)] && w2346.S4.regions == [5456] &&
    keeps w2346.S5 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r15] && w2346.S5.reg .rax == some (.load 0 40 8) &&
    w2346.S5.reg .rbx == some (.load 0 352 8) && w2346.S5.reg .rdi == some (.load 0 344 8) &&
    w2346.S5.reg .rbp == some (.ptr 0 376) && w2346.S5.reg .rsp == some (.ptr 0 24) &&
    w2346.S5.reg .r12 == some (.ptr 0 1296) && w2346.S5.reg .r13 == some (.lit 9223372036854775800) &&
    w2346.S5.reg .r14 == some (.ptr 0 1048) && loadSym w2346.S5.mem 0 24 8 == .retAddr &&
    writesWithin w2346.S5 [(0, 24, 32)] && w2346.S5.regions == [5456] &&
    keeps w2346.S6 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r15] &&
    w2346.S6.reg .rax == some (.load 0 40 8) && w2346.S6.reg .rbx == some (.load 0 352 8) &&
    w2346.S6.reg .rbp == some (.ptr 0 376) && w2346.S6.reg .rsp == some (.ptr 0 32) &&
    w2346.S6.reg .r12 == some (.ptr 0 1296) && w2346.S6.reg .r13 == some (.lit 9223372036854775800) &&
    w2346.S6.reg .r14 == some (.bin .add .W64 (.lit 32) (.load 0 344 8)) && w2346.S6.mem == [] &&
    w2346.S6.regions == [5456]) = true := by
  decide +kernel

theorem w2353_ok : (keeps w2353.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w2353.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w2353.S0.reg .rbp == some (.ptr 0 376) &&
    w2353.S0.reg .rsp == some (.ptr 0 32) && w2353.S0.reg .r12 == some (.ptr 0 1296) &&
    w2353.S0.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) && w2353.S0.mem == [] &&
    w2353.S0.regions == [5456, 40] && keeps w2353.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13] &&
    w2353.S1.reg .rax == some (.load 0 216 8) && w2353.S1.reg .rbx == some (.load 0 216 8) &&
    w2353.S1.reg .rbp == some (.ptr 0 376) && w2353.S1.reg .rsp == some (.ptr 0 32) &&
    w2353.S1.reg .r12 == some (.load 0 120 8) && w2353.S1.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) &&
    w2353.S1.reg .r15 == some (.load 0 136 8) && loadSym w2353.S1.mem 0 144 8 == .load 0 120 8 &&
    writesWithin w2353.S1 [(0, 144, 152)] && w2353.S1.regions == [5456, 40] &&
    keeps w2353.S2 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13] && w2353.S2.reg .rax == some (.load 0 216 8) &&
    w2353.S2.reg .rbx == some (.load 0 216 8) && w2353.S2.reg .rdi == some (.ptr 0 656) &&
    w2353.S2.reg .rbp == some (.ptr 0 376) && w2353.S2.reg .rsp == some (.ptr 0 24) &&
    w2353.S2.reg .r12 == some (.load 0 120 8) && w2353.S2.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) &&
    w2353.S2.reg .r15 == some (.load 0 136 8) && loadSym w2353.S2.mem 0 24 8 == .retAddr &&
    loadSym w2353.S2.mem 0 144 8 == .load 0 120 8 && writesWithin w2353.S2 [(0, 24, 32), (0, 144, 152)] &&
    w2353.S2.regions == [5456, 40] && keeps w2353.S3 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13] &&
    w2353.S3.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w2353.S3.reg .rdi == some (.load 0 56 8) &&
    w2353.S3.reg .rbp == some (.ptr 0 376) && w2353.S3.reg .rsp == some (.ptr 0 24) &&
    w2353.S3.reg .r12 == some (.load 0 120 8) && w2353.S3.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) &&
    w2353.S3.reg .r15 == some (.load 0 136 8) && loadSym w2353.S3.mem 0 24 8 == .retAddr &&
    writesWithin w2353.S3 [(0, 24, 32)] && w2353.S3.regions == [5456, 40] &&
    keeps w2353.S4 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w2353.S4.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w2353.S4.reg .rdi == some (.load 0 168 8) &&
    w2353.S4.reg .rbp == some (.ptr 0 376) && w2353.S4.reg .rsp == some (.ptr 0 24) &&
    w2353.S4.reg .r12 == some (.load 0 120 8) && w2353.S4.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) &&
    loadSym w2353.S4.mem 0 24 8 == .retAddr && writesWithin w2353.S4 [(0, 24, 32)] &&
    w2353.S4.regions == [5456, 40] && keeps w2353.S5 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w2353.S5.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w2353.S5.reg .rdi == some (.reg .r15) &&
    w2353.S5.reg .rbp == some (.ptr 0 376) && w2353.S5.reg .rsp == some (.ptr 0 24) &&
    w2353.S5.reg .r12 == some (.load 0 120 8) && w2353.S5.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) &&
    loadSym w2353.S5.mem 0 24 8 == .retAddr && writesWithin w2353.S5 [(0, 24, 32)] &&
    w2353.S5.regions == [5456, 40] && keeps w2353.S6 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w2353.S6.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w2353.S6.reg .rdi == some (.load 0 344 8) &&
    w2353.S6.reg .rbp == some (.ptr 0 376) && w2353.S6.reg .rsp == some (.ptr 0 24) &&
    w2353.S6.reg .r12 == some (.ptr 0 1296) && w2353.S6.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) &&
    loadSym w2353.S6.mem 0 24 8 == .retAddr && writesWithin w2353.S6 [(0, 24, 32)] &&
    w2353.S6.regions == [5456, 40] &&
    keeps w2353.S7 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w2353.S7.reg .rdi == some (.load 1 32 8) && w2353.S7.reg .rbp == some (.ptr 0 376) &&
    w2353.S7.reg .rsp == some (.ptr 0 24) && w2353.S7.reg .r12 == some (.ptr 0 1296) &&
    loadSym w2353.S7.mem 0 24 8 == .retAddr && writesWithin w2353.S7 [(0, 24, 32)] &&
    w2353.S7.regions == [5456, 40] &&
    keeps w2353.S8 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w2353.S8.reg .rdi == some (.load 1 8 8) && w2353.S8.reg .rbp == some (.ptr 0 376) &&
    w2353.S8.reg .rsp == some (.ptr 0 24) && w2353.S8.reg .r12 == some (.ptr 0 1296) &&
    loadSym w2353.S8.mem 0 24 8 == .retAddr && writesWithin w2353.S8 [(0, 24, 32)] &&
    w2353.S8.regions == [5456, 40]) = true := by
  decide +kernel

theorem w2358_ok : (keeps w2358.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w2358.S0.reg .rax == some (.load 0 40 8) && w2358.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) &&
    w2358.S0.reg .rbp == some (.ptr 0 376) && w2358.S0.reg .rsp == some (.ptr 0 32) &&
    w2358.S0.reg .r12 == some (.ptr 0 1296) && w2358.S0.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) &&
    w2358.S0.mem == [] && w2358.S0.regions == [5456, 16] &&
    keeps w2358.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13] &&
    w2358.S1.reg .rax == some (.load 0 216 8) && w2358.S1.reg .rbx == some (.load 0 216 8) &&
    w2358.S1.reg .rbp == some (.ptr 0 376) && w2358.S1.reg .rsp == some (.ptr 0 32) &&
    w2358.S1.reg .r12 == some (.load 0 120 8) && w2358.S1.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) &&
    w2358.S1.reg .r15 == some (.load 0 136 8) && loadSym w2358.S1.mem 0 144 8 == .load 0 120 8 &&
    writesWithin w2358.S1 [(0, 144, 152)] && w2358.S1.regions == [5456, 16] &&
    keeps w2358.S2 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13] && w2358.S2.reg .rax == some (.load 0 216 8) &&
    w2358.S2.reg .rbx == some (.load 0 216 8) && w2358.S2.reg .rdi == some (.ptr 0 656) &&
    w2358.S2.reg .rbp == some (.ptr 0 376) && w2358.S2.reg .rsp == some (.ptr 0 24) &&
    w2358.S2.reg .r12 == some (.load 0 120 8) && w2358.S2.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) &&
    w2358.S2.reg .r15 == some (.load 0 136 8) && loadSym w2358.S2.mem 0 24 8 == .retAddr &&
    loadSym w2358.S2.mem 0 144 8 == .load 0 120 8 && writesWithin w2358.S2 [(0, 24, 32), (0, 144, 152)] &&
    w2358.S2.regions == [5456, 16] && keeps w2358.S3 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13] &&
    w2358.S3.reg .rax == some (.load 0 40 8) && w2358.S3.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) &&
    w2358.S3.reg .rdi == some (.load 0 56 8) && w2358.S3.reg .rbp == some (.ptr 0 376) &&
    w2358.S3.reg .rsp == some (.ptr 0 24) && w2358.S3.reg .r12 == some (.load 0 120 8) &&
    w2358.S3.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) && w2358.S3.reg .r15 == some (.load 0 136 8) &&
    loadSym w2358.S3.mem 0 24 8 == .retAddr && writesWithin w2358.S3 [(0, 24, 32)] &&
    w2358.S3.regions == [5456, 16] && keeps w2358.S4 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w2358.S4.reg .rax == some (.load 0 40 8) && w2358.S4.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) &&
    w2358.S4.reg .rdi == some (.load 0 168 8) && w2358.S4.reg .rbp == some (.ptr 0 376) &&
    w2358.S4.reg .rsp == some (.ptr 0 24) && w2358.S4.reg .r12 == some (.load 0 120 8) &&
    w2358.S4.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) && loadSym w2358.S4.mem 0 24 8 == .retAddr &&
    writesWithin w2358.S4 [(0, 24, 32)] && w2358.S4.regions == [5456, 16] &&
    keeps w2358.S5 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w2358.S5.reg .rax == some (.load 0 40 8) && w2358.S5.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) &&
    w2358.S5.reg .rdi == some (.reg .r15) && w2358.S5.reg .rbp == some (.ptr 0 376) &&
    w2358.S5.reg .rsp == some (.ptr 0 24) && w2358.S5.reg .r12 == some (.load 0 120 8) &&
    w2358.S5.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) && loadSym w2358.S5.mem 0 24 8 == .retAddr &&
    writesWithin w2358.S5 [(0, 24, 32)] && w2358.S5.regions == [5456, 16] &&
    keeps w2358.S6 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w2358.S6.reg .rax == some (.load 0 40 8) && w2358.S6.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) &&
    w2358.S6.reg .rdi == some (.load 0 344 8) && w2358.S6.reg .rbp == some (.ptr 0 376) &&
    w2358.S6.reg .rsp == some (.ptr 0 24) && w2358.S6.reg .r12 == some (.ptr 0 1296) &&
    w2358.S6.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) && loadSym w2358.S6.mem 0 24 8 == .retAddr &&
    writesWithin w2358.S6 [(0, 24, 32)] && w2358.S6.regions == [5456, 16] &&
    keeps w2358.S7 [.rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w2358.S7.reg .rax == some (.load 0 40 8) && w2358.S7.reg .rdi == some (.load 1 8 8) &&
    w2358.S7.reg .rbp == some (.ptr 0 376) && w2358.S7.reg .rsp == some (.ptr 0 24) &&
    w2358.S7.reg .r12 == some (.ptr 0 1296) && loadSym w2358.S7.mem 0 24 8 == .retAddr &&
    writesWithin w2358.S7 [(0, 24, 32)] && w2358.S7.regions == [5456, 16]) = true := by
  decide +kernel

theorem w2364_ok : (keeps w2364.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w2364.S0.reg .rax == some (.load 0 40 8) && w2364.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) &&
    w2364.S0.reg .rbp == some (.ptr 0 376) && w2364.S0.reg .rsp == some (.ptr 0 32) &&
    w2364.S0.reg .r12 == some (.ptr 0 1296) && w2364.S0.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) &&
    w2364.S0.mem == [] && w2364.S0.regions == [5456] &&
    keeps w2364.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13] &&
    w2364.S1.reg .rax == some (.load 0 216 8) && w2364.S1.reg .rbx == some (.load 0 216 8) &&
    w2364.S1.reg .rbp == some (.ptr 0 376) && w2364.S1.reg .rsp == some (.ptr 0 32) &&
    w2364.S1.reg .r12 == some (.load 0 120 8) && w2364.S1.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) &&
    w2364.S1.reg .r15 == some (.load 0 136 8) && loadSym w2364.S1.mem 0 144 8 == .load 0 120 8 &&
    writesWithin w2364.S1 [(0, 144, 152)] && w2364.S1.regions == [5456] &&
    keeps w2364.S2 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13] && w2364.S2.reg .rax == some (.load 0 216 8) &&
    w2364.S2.reg .rbx == some (.load 0 216 8) && w2364.S2.reg .rdi == some (.ptr 0 656) &&
    w2364.S2.reg .rbp == some (.ptr 0 376) && w2364.S2.reg .rsp == some (.ptr 0 24) &&
    w2364.S2.reg .r12 == some (.load 0 120 8) && w2364.S2.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) &&
    w2364.S2.reg .r15 == some (.load 0 136 8) && loadSym w2364.S2.mem 0 24 8 == .retAddr &&
    loadSym w2364.S2.mem 0 144 8 == .load 0 120 8 && writesWithin w2364.S2 [(0, 24, 32), (0, 144, 152)] &&
    w2364.S2.regions == [5456] && keeps w2364.S3 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13] &&
    w2364.S3.reg .rax == some (.load 0 40 8) && w2364.S3.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) &&
    w2364.S3.reg .rdi == some (.load 0 56 8) && w2364.S3.reg .rbp == some (.ptr 0 376) &&
    w2364.S3.reg .rsp == some (.ptr 0 24) && w2364.S3.reg .r12 == some (.load 0 120 8) &&
    w2364.S3.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) && w2364.S3.reg .r15 == some (.load 0 136 8) &&
    loadSym w2364.S3.mem 0 24 8 == .retAddr && writesWithin w2364.S3 [(0, 24, 32)] && w2364.S3.regions == [5456] &&
    keeps w2364.S4 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w2364.S4.reg .rax == some (.load 0 40 8) && w2364.S4.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) &&
    w2364.S4.reg .rdi == some (.load 0 168 8) && w2364.S4.reg .rbp == some (.ptr 0 376) &&
    w2364.S4.reg .rsp == some (.ptr 0 24) && w2364.S4.reg .r12 == some (.load 0 120 8) &&
    w2364.S4.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) && loadSym w2364.S4.mem 0 24 8 == .retAddr &&
    writesWithin w2364.S4 [(0, 24, 32)] && w2364.S4.regions == [5456] &&
    keeps w2364.S5 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w2364.S5.reg .rax == some (.load 0 40 8) && w2364.S5.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) &&
    w2364.S5.reg .rdi == some (.reg .r15) && w2364.S5.reg .rbp == some (.ptr 0 376) &&
    w2364.S5.reg .rsp == some (.ptr 0 24) && w2364.S5.reg .r12 == some (.load 0 120 8) &&
    w2364.S5.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) && loadSym w2364.S5.mem 0 24 8 == .retAddr &&
    writesWithin w2364.S5 [(0, 24, 32)] && w2364.S5.regions == [5456] &&
    keeps w2364.S6 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w2364.S6.reg .rax == some (.load 0 40 8) && w2364.S6.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) &&
    w2364.S6.reg .rdi == some (.load 0 344 8) && w2364.S6.reg .rbp == some (.ptr 0 376) &&
    w2364.S6.reg .rsp == some (.ptr 0 24) && w2364.S6.reg .r12 == some (.ptr 0 1296) &&
    w2364.S6.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) && loadSym w2364.S6.mem 0 24 8 == .retAddr &&
    writesWithin w2364.S6 [(0, 24, 32)] && w2364.S6.regions == [5456]) = true := by
  decide +kernel

theorem w2374_ok : (keeps w2374.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w2374.S0.reg .rax == some (.load 0 216 8) && w2374.S0.reg .rbx == some (.load 0 216 8) &&
    w2374.S0.reg .rbp == some (.ptr 0 376) && w2374.S0.reg .rsp == some (.ptr 0 32) &&
    w2374.S0.reg .r12 == some (.load 0 120 8) && w2374.S0.reg .r15 == some (.load 0 136 8) &&
    loadSym w2374.S0.mem 0 144 8 == .load 0 120 8 && writesWithin w2374.S0 [(0, 144, 152)] &&
    w2374.S0.regions == [5456] && keeps w2374.S1 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w2374.S1.reg .rax == some (.load 0 216 8) && w2374.S1.reg .rbx == some (.load 0 216 8) &&
    w2374.S1.reg .rdi == some (.ptr 0 656) && w2374.S1.reg .rbp == some (.ptr 0 376) &&
    w2374.S1.reg .rsp == some (.ptr 0 24) && w2374.S1.reg .r12 == some (.load 0 120 8) &&
    w2374.S1.reg .r15 == some (.load 0 136 8) && loadSym w2374.S1.mem 0 24 8 == .retAddr &&
    loadSym w2374.S1.mem 0 144 8 == .load 0 120 8 && writesWithin w2374.S1 [(0, 24, 32), (0, 144, 152)] &&
    w2374.S1.regions == [5456] && keeps w2374.S2 [.rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w2374.S2.reg .rax == some (.load 0 40 8) && w2374.S2.reg .rdi == some (.load 0 56 8) &&
    w2374.S2.reg .rbp == some (.ptr 0 376) && w2374.S2.reg .rsp == some (.ptr 0 24) &&
    w2374.S2.reg .r12 == some (.load 0 120 8) && w2374.S2.reg .r15 == some (.load 0 136 8) &&
    loadSym w2374.S2.mem 0 24 8 == .retAddr && writesWithin w2374.S2 [(0, 24, 32)] && w2374.S2.regions == [5456] &&
    keeps w2374.S3 [.rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w2374.S3.reg .rax == some (.load 0 40 8) && w2374.S3.reg .rdi == some (.load 0 168 8) &&
    w2374.S3.reg .rbp == some (.ptr 0 376) && w2374.S3.reg .rsp == some (.ptr 0 24) &&
    w2374.S3.reg .r12 == some (.load 0 120 8) && loadSym w2374.S3.mem 0 24 8 == .retAddr &&
    writesWithin w2374.S3 [(0, 24, 32)] && w2374.S3.regions == [5456] &&
    keeps w2374.S4 [.rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w2374.S4.reg .rax == some (.load 0 40 8) && w2374.S4.reg .rdi == some (.reg .r15) &&
    w2374.S4.reg .rbp == some (.ptr 0 376) && w2374.S4.reg .rsp == some (.ptr 0 24) &&
    w2374.S4.reg .r12 == some (.load 0 120 8) && loadSym w2374.S4.mem 0 24 8 == .retAddr &&
    writesWithin w2374.S4 [(0, 24, 32)] && w2374.S4.regions == [5456]) = true := by
  decide +kernel

theorem w2381_ok : (keeps w2381.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w2381.S0.reg .rax == some (.load 0 216 8) && w2381.S0.reg .rbx == some (.load 0 216 8) &&
    w2381.S0.reg .rbp == some (.ptr 0 376) && w2381.S0.reg .rsp == some (.ptr 0 32) &&
    w2381.S0.reg .r15 == some (.load 0 136 8) && loadSym w2381.S0.mem 0 144 8 == .reg .r12 &&
    writesWithin w2381.S0 [(0, 144, 152)] && w2381.S0.regions == [5456] &&
    keeps w2381.S1 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w2381.S1.reg .rax == some (.load 0 216 8) && w2381.S1.reg .rbx == some (.load 0 216 8) &&
    w2381.S1.reg .rdi == some (.ptr 0 656) && w2381.S1.reg .rbp == some (.ptr 0 376) &&
    w2381.S1.reg .rsp == some (.ptr 0 24) && w2381.S1.reg .r15 == some (.load 0 136 8) &&
    loadSym w2381.S1.mem 0 24 8 == .retAddr && loadSym w2381.S1.mem 0 144 8 == .reg .r12 &&
    writesWithin w2381.S1 [(0, 24, 32), (0, 144, 152)] && w2381.S1.regions == [5456] &&
    keeps w2381.S2 [.rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w2381.S2.reg .rax == some (.load 0 40 8) && w2381.S2.reg .rdi == some (.load 0 56 8) &&
    w2381.S2.reg .rbp == some (.ptr 0 376) && w2381.S2.reg .rsp == some (.ptr 0 24) &&
    w2381.S2.reg .r15 == some (.load 0 136 8) && loadSym w2381.S2.mem 0 24 8 == .retAddr &&
    writesWithin w2381.S2 [(0, 24, 32)] && w2381.S2.regions == [5456] &&
    keeps w2381.S3 [.rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2381.S3.reg .rax == some (.load 0 40 8) && w2381.S3.reg .rdi == some (.load 0 168 8) &&
    w2381.S3.reg .rbp == some (.ptr 0 376) && w2381.S3.reg .rsp == some (.ptr 0 24) &&
    loadSym w2381.S3.mem 0 24 8 == .retAddr && writesWithin w2381.S3 [(0, 24, 32)] &&
    w2381.S3.regions == [5456]) = true := by
  decide +kernel

theorem w2387_ok : (keeps w2387.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w2387.S0.reg .rax == some (.load 0 216 8) && w2387.S0.reg .rbx == some (.load 0 216 8) &&
    w2387.S0.reg .rbp == some (.ptr 0 376) && w2387.S0.reg .rsp == some (.ptr 0 32) &&
    w2387.S0.reg .r15 == some (.load 0 136 8) && loadSym w2387.S0.mem 0 144 8 == .reg .r12 &&
    writesWithin w2387.S0 [(0, 144, 152)] && w2387.S0.regions == [5456] &&
    keeps w2387.S1 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w2387.S1.reg .rax == some (.load 0 216 8) && w2387.S1.reg .rbx == some (.load 0 216 8) &&
    w2387.S1.reg .rdi == some (.ptr 0 656) && w2387.S1.reg .rbp == some (.ptr 0 376) &&
    w2387.S1.reg .rsp == some (.ptr 0 24) && w2387.S1.reg .r15 == some (.load 0 136 8) &&
    loadSym w2387.S1.mem 0 24 8 == .retAddr && loadSym w2387.S1.mem 0 144 8 == .reg .r12 &&
    writesWithin w2387.S1 [(0, 24, 32), (0, 144, 152)] && w2387.S1.regions == [5456] &&
    keeps w2387.S2 [.rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w2387.S2.reg .rax == some (.load 0 40 8) && w2387.S2.reg .rdi == some (.load 0 56 8) &&
    w2387.S2.reg .rbp == some (.ptr 0 376) && w2387.S2.reg .rsp == some (.ptr 0 24) &&
    w2387.S2.reg .r15 == some (.load 0 136 8) && loadSym w2387.S2.mem 0 24 8 == .retAddr &&
    writesWithin w2387.S2 [(0, 24, 32)] && w2387.S2.regions == [5456]) = true := by
  decide +kernel

theorem w2394_ok : (keeps w2394.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2394.S0.reg .rax == some (.load 0 216 8) && w2394.S0.reg .rbx == some (.load 0 216 8) &&
    w2394.S0.reg .rbp == some (.ptr 0 376) && w2394.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w2394.S0.mem 0 144 8 == .reg .r12 && writesWithin w2394.S0 [(0, 144, 152)] &&
    w2394.S0.regions == [5456] && keeps w2394.S1 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2394.S1.reg .rax == some (.load 0 216 8) && w2394.S1.reg .rbx == some (.load 0 216 8) &&
    w2394.S1.reg .rdi == some (.ptr 0 656) && w2394.S1.reg .rbp == some (.ptr 0 376) &&
    w2394.S1.reg .rsp == some (.ptr 0 24) && loadSym w2394.S1.mem 0 24 8 == .retAddr &&
    loadSym w2394.S1.mem 0 144 8 == .reg .r12 && writesWithin w2394.S1 [(0, 24, 32), (0, 144, 152)] &&
    w2394.S1.regions == [5456]) = true := by
  decide +kernel

theorem w2402_ok : (keeps w2402.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w2402.S0.reg .rbx == some (.load 0 5400 8) && w2402.S0.reg .rbp == some (.load 0 5440 8) &&
    w2402.S0.reg .rsp == some (.ptr 0 5456) && w2402.S0.reg .r12 == some (.load 0 5408 8) &&
    w2402.S0.reg .r13 == some (.load 0 5416 8) && w2402.S0.reg .r14 == some (.load 0 5424 8) &&
    w2402.S0.reg .r15 == some (.load 0 5432 8) && w2402.S0.mem == [] && w2402.S0.regions == [5456] &&
    keeps w2402.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2402.S1.reg .rdi == some (.load 0 1096 8) && w2402.S1.reg .rbp == some (.ptr 0 376) &&
    w2402.S1.reg .rsp == some (.ptr 0 24) && loadSym w2402.S1.mem 0 24 8 == .retAddr &&
    writesWithin w2402.S1 [(0, 24, 32)] && w2402.S1.regions == [5456] &&
    keeps w2402.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2402.S2.reg .rdi == some (.load 0 312 8) && w2402.S2.reg .rbp == some (.ptr 0 376) &&
    w2402.S2.reg .rsp == some (.ptr 0 24) && loadSym w2402.S2.mem 0 24 8 == .retAddr &&
    writesWithin w2402.S2 [(0, 24, 32)] && w2402.S2.regions == [5456] &&
    keeps w2402.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2402.S3.reg .rdi == some (.load 0 912 8) && w2402.S3.reg .rbp == some (.ptr 0 376) &&
    w2402.S3.reg .rsp == some (.ptr 0 24) && loadSym w2402.S3.mem 0 24 8 == .retAddr &&
    writesWithin w2402.S3 [(0, 24, 32)] && w2402.S3.regions == [5456] &&
    keeps w2402.S4 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2402.S4.reg .rdi == some (.load 0 328 8) && w2402.S4.reg .rbp == some (.ptr 0 376) &&
    w2402.S4.reg .rsp == some (.ptr 0 24) && loadSym w2402.S4.mem 0 24 8 == .retAddr &&
    writesWithin w2402.S4 [(0, 24, 32)] && w2402.S4.regions == [5456] &&
    keeps w2402.S5 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2402.S5.reg .rdi == some (.load 0 1168 8) && w2402.S5.reg .rbp == some (.ptr 0 376) &&
    w2402.S5.reg .rsp == some (.ptr 0 24) && loadSym w2402.S5.mem 0 24 8 == .retAddr &&
    writesWithin w2402.S5 [(0, 24, 32)] && w2402.S5.regions == [5456] &&
    keeps w2402.S6 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2402.S6.reg .rdi == some (.load 0 72 8) && w2402.S6.reg .rbp == some (.ptr 0 376) &&
    w2402.S6.reg .rsp == some (.ptr 0 24) && loadSym w2402.S6.mem 0 24 8 == .retAddr &&
    writesWithin w2402.S6 [(0, 24, 32)] && w2402.S6.regions == [5456] &&
    keeps w2402.S7 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2402.S7.reg .rdi == some (.load 0 96 8) && w2402.S7.reg .rbp == some (.ptr 0 376) &&
    w2402.S7.reg .rsp == some (.ptr 0 24) && loadSym w2402.S7.mem 0 24 8 == .retAddr &&
    writesWithin w2402.S7 [(0, 24, 32)] && w2402.S7.regions == [5456]) = true := by
  decide +kernel

theorem w2406_ok : (keeps w2406.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w2406.S0.reg .rbx == some (.load 0 5400 8) && w2406.S0.reg .rbp == some (.load 0 5440 8) &&
    w2406.S0.reg .rsp == some (.ptr 0 5456) && w2406.S0.reg .r12 == some (.load 0 5408 8) &&
    w2406.S0.reg .r13 == some (.load 0 5416 8) && w2406.S0.reg .r14 == some (.load 0 5424 8) &&
    w2406.S0.reg .r15 == some (.load 0 5432 8) && w2406.S0.mem == [] && w2406.S0.regions == [5456] &&
    keeps w2406.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2406.S1.reg .rdi == some (.load 0 1096 8) && w2406.S1.reg .rbp == some (.ptr 0 376) &&
    w2406.S1.reg .rsp == some (.ptr 0 24) && loadSym w2406.S1.mem 0 24 8 == .retAddr &&
    writesWithin w2406.S1 [(0, 24, 32)] && w2406.S1.regions == [5456] &&
    keeps w2406.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2406.S2.reg .rdi == some (.load 0 312 8) && w2406.S2.reg .rbp == some (.ptr 0 376) &&
    w2406.S2.reg .rsp == some (.ptr 0 24) && loadSym w2406.S2.mem 0 24 8 == .retAddr &&
    writesWithin w2406.S2 [(0, 24, 32)] && w2406.S2.regions == [5456] &&
    keeps w2406.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2406.S3.reg .rdi == some (.load 0 912 8) && w2406.S3.reg .rbp == some (.ptr 0 376) &&
    w2406.S3.reg .rsp == some (.ptr 0 24) && loadSym w2406.S3.mem 0 24 8 == .retAddr &&
    writesWithin w2406.S3 [(0, 24, 32)] && w2406.S3.regions == [5456] &&
    keeps w2406.S4 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2406.S4.reg .rdi == some (.load 0 328 8) && w2406.S4.reg .rbp == some (.ptr 0 376) &&
    w2406.S4.reg .rsp == some (.ptr 0 24) && loadSym w2406.S4.mem 0 24 8 == .retAddr &&
    writesWithin w2406.S4 [(0, 24, 32)] && w2406.S4.regions == [5456] &&
    keeps w2406.S5 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2406.S5.reg .rdi == some (.load 0 1168 8) && w2406.S5.reg .rbp == some (.ptr 0 376) &&
    w2406.S5.reg .rsp == some (.ptr 0 24) && loadSym w2406.S5.mem 0 24 8 == .retAddr &&
    writesWithin w2406.S5 [(0, 24, 32)] && w2406.S5.regions == [5456] &&
    keeps w2406.S6 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2406.S6.reg .rdi == some (.load 0 72 8) && w2406.S6.reg .rbp == some (.ptr 0 376) &&
    w2406.S6.reg .rsp == some (.ptr 0 24) && loadSym w2406.S6.mem 0 24 8 == .retAddr &&
    writesWithin w2406.S6 [(0, 24, 32)] && w2406.S6.regions == [5456]) = true := by
  decide +kernel

theorem w2411_ok : (keeps w2411.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w2411.S0.reg .rbx == some (.load 0 5400 8) && w2411.S0.reg .rbp == some (.load 0 5440 8) &&
    w2411.S0.reg .rsp == some (.ptr 0 5456) && w2411.S0.reg .r12 == some (.load 0 5408 8) &&
    w2411.S0.reg .r13 == some (.load 0 5416 8) && w2411.S0.reg .r14 == some (.load 0 5424 8) &&
    w2411.S0.reg .r15 == some (.load 0 5432 8) && w2411.S0.mem == [] && w2411.S0.regions == [5456] &&
    keeps w2411.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2411.S1.reg .rdi == some (.load 0 1096 8) && w2411.S1.reg .rbp == some (.ptr 0 376) &&
    w2411.S1.reg .rsp == some (.ptr 0 24) && loadSym w2411.S1.mem 0 24 8 == .retAddr &&
    writesWithin w2411.S1 [(0, 24, 32)] && w2411.S1.regions == [5456] &&
    keeps w2411.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2411.S2.reg .rdi == some (.load 0 312 8) && w2411.S2.reg .rbp == some (.ptr 0 376) &&
    w2411.S2.reg .rsp == some (.ptr 0 24) && loadSym w2411.S2.mem 0 24 8 == .retAddr &&
    writesWithin w2411.S2 [(0, 24, 32)] && w2411.S2.regions == [5456] &&
    keeps w2411.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2411.S3.reg .rdi == some (.load 0 912 8) && w2411.S3.reg .rbp == some (.ptr 0 376) &&
    w2411.S3.reg .rsp == some (.ptr 0 24) && loadSym w2411.S3.mem 0 24 8 == .retAddr &&
    writesWithin w2411.S3 [(0, 24, 32)] && w2411.S3.regions == [5456] &&
    keeps w2411.S4 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2411.S4.reg .rdi == some (.load 0 328 8) && w2411.S4.reg .rbp == some (.ptr 0 376) &&
    w2411.S4.reg .rsp == some (.ptr 0 24) && loadSym w2411.S4.mem 0 24 8 == .retAddr &&
    writesWithin w2411.S4 [(0, 24, 32)] && w2411.S4.regions == [5456] &&
    keeps w2411.S5 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2411.S5.reg .rdi == some (.load 0 1168 8) && w2411.S5.reg .rbp == some (.ptr 0 376) &&
    w2411.S5.reg .rsp == some (.ptr 0 24) && loadSym w2411.S5.mem 0 24 8 == .retAddr &&
    writesWithin w2411.S5 [(0, 24, 32)] && w2411.S5.regions == [5456]) = true := by
  decide +kernel

theorem w2434_ok : (keeps w2434.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2434.S0.reg .rbx == some (.ptr 0 1296) && w2434.S0.reg .rdi == some (.ptr 0 656) &&
    w2434.S0.reg .rbp == some (.ptr 0 376) && w2434.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w2434.S0.mem 0 24 8 == .retAddr && writesWithin w2434.S0 [(0, 24, 32)] && w2434.S0.regions == [5456] &&
    keeps w2434.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2434.S1.reg .rbx == some (.ptr 0 1296) && w2434.S1.reg .rdi == some (.load 0 56 8) &&
    w2434.S1.reg .rbp == some (.ptr 0 376) && w2434.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w2434.S1.mem 0 24 8 == .retAddr && writesWithin w2434.S1 [(0, 24, 32)] && w2434.S1.regions == [5456] &&
    keeps w2434.S2 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2434.S2.reg .rbx == some (.ptr 0 1296) && w2434.S2.reg .rdi == some (.load 0 1352 8) &&
    w2434.S2.reg .rbp == some (.ptr 0 376) && w2434.S2.reg .rsp == some (.ptr 0 24) &&
    loadSym w2434.S2.mem 0 24 8 == .retAddr && writesWithin w2434.S2 [(0, 24, 32)] && w2434.S2.regions == [5456] &&
    keeps w2434.S3 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2434.S3.reg .rbx == some (.ptr 0 1296) && w2434.S3.reg .rdi == some (.load 0 1328 8) &&
    w2434.S3.reg .rbp == some (.ptr 0 376) && w2434.S3.reg .rsp == some (.ptr 0 24) &&
    loadSym w2434.S3.mem 0 24 8 == .retAddr && writesWithin w2434.S3 [(0, 24, 32)] && w2434.S3.regions == [5456] &&
    keeps w2434.S4 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2434.S4.reg .rbx == some (.ptr 0 1296) && w2434.S4.reg .rdi == some (.load 0 1304 8) &&
    w2434.S4.reg .rbp == some (.ptr 0 376) && w2434.S4.reg .rsp == some (.ptr 0 24) &&
    loadSym w2434.S4.mem 0 24 8 == .retAddr && writesWithin w2434.S4 [(0, 24, 32)] &&
    w2434.S4.regions == [5456]) = true := by
  decide +kernel

end

end X86.Pilot.StackOpenWalksW14
