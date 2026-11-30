module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym

/-!
# `stack_open::open`: the walks from directives 2439 to 2482

From `scripts/walkgen.py Stack_open_open` (its draft's walks starting in this range, the cuts of the whole function).
Region 0 is the stack, 5456 bytes up to the return address's end (the body's RSP, `B m`, at 32), each walk's decided
check (`wI_ok`) its leaves' registers, writes and regions.
-/

namespace X86.Pilot.StackOpenWalksW15

open X86.Sym X86.Code.F.Stack_open_open

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w2439` from directive 2439, `.LStack_open_open_309:`. -/
def S2439 : SState := (init [5456] [(.rbx, .ptr 0 1296), (.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w2444` from directive 2444, `.LStack_open_open_311:`. -/
def S2444 : SState := (init [5456] [(.rbx, .ptr 0 1296), (.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w2449` from directive 2449, `.LStack_open_open_313:`. -/
def S2449 : SState := (init [5456] [(.rbx, .ptr 0 1296), (.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w2454` from directive 2454, `.LStack_open_open_315:`. -/
def S2454 : SState := (init [5456] [(.rbx, .ptr 0 1296), (.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w2457` from directive 2457, `.LStack_open_open_316:`. -/
def S2457 : SState := (init [5456] [(.rbx, .ptr 0 1296), (.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w2462` from directive 2462, `.LStack_open_open_318:`. -/
def S2462 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w2467` from directive 2467, `.LStack_open_open_320:`. -/
def S2467 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w2472` from directive 2472, `.LStack_open_open_322:`. -/
def S2472 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w2477` from directive 2477, `.LStack_open_open_324:`. -/
def S2477 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w2482` from directive 2482, `.LStack_open_open_326:`. -/
def S2482 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4

sym_walk w2439 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2439 S2439
sym_walk w2444 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2444 S2444
sym_walk w2449 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2449 S2449
sym_walk w2454 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2454 S2454
sym_walk w2457 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2457 S2457
sym_walk w2462 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2462 S2462
sym_walk w2467 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2467 S2467
sym_walk w2472 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2472 S2472
sym_walk w2477 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2477 S2477
sym_walk w2482 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 2482 S2482

theorem w2439_ok : (keeps w2439.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2439.S0.reg .rbx == some (.ptr 0 1296) && w2439.S0.reg .rdi == some (.ptr 0 656) &&
    w2439.S0.reg .rbp == some (.ptr 0 376) && w2439.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w2439.S0.mem 0 24 8 == .retAddr && writesWithin w2439.S0 [(0, 24, 32)] && w2439.S0.regions == [5456] &&
    keeps w2439.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2439.S1.reg .rbx == some (.ptr 0 1296) && w2439.S1.reg .rdi == some (.load 0 56 8) &&
    w2439.S1.reg .rbp == some (.ptr 0 376) && w2439.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w2439.S1.mem 0 24 8 == .retAddr && writesWithin w2439.S1 [(0, 24, 32)] && w2439.S1.regions == [5456] &&
    keeps w2439.S2 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2439.S2.reg .rbx == some (.ptr 0 1296) && w2439.S2.reg .rdi == some (.load 0 1352 8) &&
    w2439.S2.reg .rbp == some (.ptr 0 376) && w2439.S2.reg .rsp == some (.ptr 0 24) &&
    loadSym w2439.S2.mem 0 24 8 == .retAddr && writesWithin w2439.S2 [(0, 24, 32)] && w2439.S2.regions == [5456] &&
    keeps w2439.S3 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2439.S3.reg .rbx == some (.ptr 0 1296) && w2439.S3.reg .rdi == some (.load 0 1328 8) &&
    w2439.S3.reg .rbp == some (.ptr 0 376) && w2439.S3.reg .rsp == some (.ptr 0 24) &&
    loadSym w2439.S3.mem 0 24 8 == .retAddr && writesWithin w2439.S3 [(0, 24, 32)] &&
    w2439.S3.regions == [5456]) = true := by
  decide +kernel

theorem w2444_ok : (keeps w2444.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2444.S0.reg .rbx == some (.ptr 0 1296) && w2444.S0.reg .rdi == some (.ptr 0 656) &&
    w2444.S0.reg .rbp == some (.ptr 0 376) && w2444.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w2444.S0.mem 0 24 8 == .retAddr && writesWithin w2444.S0 [(0, 24, 32)] && w2444.S0.regions == [5456] &&
    keeps w2444.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2444.S1.reg .rbx == some (.ptr 0 1296) && w2444.S1.reg .rdi == some (.load 0 56 8) &&
    w2444.S1.reg .rbp == some (.ptr 0 376) && w2444.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w2444.S1.mem 0 24 8 == .retAddr && writesWithin w2444.S1 [(0, 24, 32)] && w2444.S1.regions == [5456] &&
    keeps w2444.S2 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2444.S2.reg .rbx == some (.ptr 0 1296) && w2444.S2.reg .rdi == some (.load 0 1352 8) &&
    w2444.S2.reg .rbp == some (.ptr 0 376) && w2444.S2.reg .rsp == some (.ptr 0 24) &&
    loadSym w2444.S2.mem 0 24 8 == .retAddr && writesWithin w2444.S2 [(0, 24, 32)] &&
    w2444.S2.regions == [5456]) = true := by
  decide +kernel

theorem w2449_ok : (keeps w2449.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2449.S0.reg .rbx == some (.ptr 0 1296) && w2449.S0.reg .rdi == some (.ptr 0 656) &&
    w2449.S0.reg .rbp == some (.ptr 0 376) && w2449.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w2449.S0.mem 0 24 8 == .retAddr && writesWithin w2449.S0 [(0, 24, 32)] && w2449.S0.regions == [5456] &&
    keeps w2449.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2449.S1.reg .rbx == some (.ptr 0 1296) && w2449.S1.reg .rdi == some (.load 0 56 8) &&
    w2449.S1.reg .rbp == some (.ptr 0 376) && w2449.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w2449.S1.mem 0 24 8 == .retAddr && writesWithin w2449.S1 [(0, 24, 32)] &&
    w2449.S1.regions == [5456]) = true := by
  decide +kernel

theorem w2454_ok : (keeps w2454.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2454.S0.reg .rbx == some (.ptr 0 1296) && w2454.S0.reg .rdi == some (.ptr 0 656) &&
    w2454.S0.reg .rbp == some (.ptr 0 376) && w2454.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w2454.S0.mem 0 24 8 == .retAddr && writesWithin w2454.S0 [(0, 24, 32)] &&
    w2454.S0.regions == [5456]) = true := by
  decide +kernel

theorem w2457_ok : (keeps w2457.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w2457.S0.reg .rbx == some (.load 0 5400 8) && w2457.S0.reg .rbp == some (.load 0 5440 8) &&
    w2457.S0.reg .rsp == some (.ptr 0 5456) && w2457.S0.reg .r12 == some (.load 0 5408 8) &&
    w2457.S0.reg .r13 == some (.load 0 5416 8) && w2457.S0.reg .r14 == some (.load 0 5424 8) &&
    w2457.S0.reg .r15 == some (.load 0 5432 8) && w2457.S0.mem == [] && w2457.S0.regions == [5456] &&
    keeps w2457.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2457.S1.reg .rbx == some (.ptr 0 1296) && w2457.S1.reg .rdi == some (.load 0 1096 8) &&
    w2457.S1.reg .rbp == some (.ptr 0 376) && w2457.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w2457.S1.mem 0 24 8 == .retAddr && writesWithin w2457.S1 [(0, 24, 32)] && w2457.S1.regions == [5456] &&
    keeps w2457.S2 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2457.S2.reg .rbx == some (.ptr 0 1296) && w2457.S2.reg .rdi == some (.load 0 312 8) &&
    w2457.S2.reg .rbp == some (.ptr 0 376) && w2457.S2.reg .rsp == some (.ptr 0 24) &&
    loadSym w2457.S2.mem 0 24 8 == .retAddr && writesWithin w2457.S2 [(0, 24, 32)] && w2457.S2.regions == [5456] &&
    keeps w2457.S3 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2457.S3.reg .rbx == some (.ptr 0 1296) && w2457.S3.reg .rdi == some (.load 0 912 8) &&
    w2457.S3.reg .rbp == some (.ptr 0 376) && w2457.S3.reg .rsp == some (.ptr 0 24) &&
    loadSym w2457.S3.mem 0 24 8 == .retAddr && writesWithin w2457.S3 [(0, 24, 32)] && w2457.S3.regions == [5456] &&
    keeps w2457.S4 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2457.S4.reg .rbx == some (.ptr 0 1296) && w2457.S4.reg .rdi == some (.load 0 328 8) &&
    w2457.S4.reg .rbp == some (.ptr 0 376) && w2457.S4.reg .rsp == some (.ptr 0 24) &&
    loadSym w2457.S4.mem 0 24 8 == .retAddr && writesWithin w2457.S4 [(0, 24, 32)] && w2457.S4.regions == [5456] &&
    keeps w2457.S5 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2457.S5.reg .rbx == some (.ptr 0 1296) && w2457.S5.reg .rdi == some (.load 0 1168 8) &&
    w2457.S5.reg .rbp == some (.ptr 0 376) && w2457.S5.reg .rsp == some (.ptr 0 24) &&
    loadSym w2457.S5.mem 0 24 8 == .retAddr && writesWithin w2457.S5 [(0, 24, 32)] &&
    w2457.S5.regions == [5456]) = true := by
  decide +kernel

theorem w2462_ok : (keeps w2462.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w2462.S0.reg .rbx == some (.load 0 5400 8) && w2462.S0.reg .rbp == some (.load 0 5440 8) &&
    w2462.S0.reg .rsp == some (.ptr 0 5456) && w2462.S0.reg .r12 == some (.load 0 5408 8) &&
    w2462.S0.reg .r13 == some (.load 0 5416 8) && w2462.S0.reg .r14 == some (.load 0 5424 8) &&
    w2462.S0.reg .r15 == some (.load 0 5432 8) && w2462.S0.mem == [] && w2462.S0.regions == [5456] &&
    keeps w2462.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2462.S1.reg .rdi == some (.load 0 1096 8) && w2462.S1.reg .rbp == some (.ptr 0 376) &&
    w2462.S1.reg .rsp == some (.ptr 0 24) && loadSym w2462.S1.mem 0 24 8 == .retAddr &&
    writesWithin w2462.S1 [(0, 24, 32)] && w2462.S1.regions == [5456] &&
    keeps w2462.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2462.S2.reg .rdi == some (.load 0 312 8) && w2462.S2.reg .rbp == some (.ptr 0 376) &&
    w2462.S2.reg .rsp == some (.ptr 0 24) && loadSym w2462.S2.mem 0 24 8 == .retAddr &&
    writesWithin w2462.S2 [(0, 24, 32)] && w2462.S2.regions == [5456] &&
    keeps w2462.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2462.S3.reg .rdi == some (.load 0 912 8) && w2462.S3.reg .rbp == some (.ptr 0 376) &&
    w2462.S3.reg .rsp == some (.ptr 0 24) && loadSym w2462.S3.mem 0 24 8 == .retAddr &&
    writesWithin w2462.S3 [(0, 24, 32)] && w2462.S3.regions == [5456] &&
    keeps w2462.S4 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2462.S4.reg .rdi == some (.load 0 328 8) && w2462.S4.reg .rbp == some (.ptr 0 376) &&
    w2462.S4.reg .rsp == some (.ptr 0 24) && loadSym w2462.S4.mem 0 24 8 == .retAddr &&
    writesWithin w2462.S4 [(0, 24, 32)] && w2462.S4.regions == [5456]) = true := by
  decide +kernel

theorem w2467_ok : (keeps w2467.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w2467.S0.reg .rbx == some (.load 0 5400 8) && w2467.S0.reg .rbp == some (.load 0 5440 8) &&
    w2467.S0.reg .rsp == some (.ptr 0 5456) && w2467.S0.reg .r12 == some (.load 0 5408 8) &&
    w2467.S0.reg .r13 == some (.load 0 5416 8) && w2467.S0.reg .r14 == some (.load 0 5424 8) &&
    w2467.S0.reg .r15 == some (.load 0 5432 8) && w2467.S0.mem == [] && w2467.S0.regions == [5456] &&
    keeps w2467.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2467.S1.reg .rdi == some (.load 0 1096 8) && w2467.S1.reg .rbp == some (.ptr 0 376) &&
    w2467.S1.reg .rsp == some (.ptr 0 24) && loadSym w2467.S1.mem 0 24 8 == .retAddr &&
    writesWithin w2467.S1 [(0, 24, 32)] && w2467.S1.regions == [5456] &&
    keeps w2467.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2467.S2.reg .rdi == some (.load 0 312 8) && w2467.S2.reg .rbp == some (.ptr 0 376) &&
    w2467.S2.reg .rsp == some (.ptr 0 24) && loadSym w2467.S2.mem 0 24 8 == .retAddr &&
    writesWithin w2467.S2 [(0, 24, 32)] && w2467.S2.regions == [5456] &&
    keeps w2467.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2467.S3.reg .rdi == some (.load 0 912 8) && w2467.S3.reg .rbp == some (.ptr 0 376) &&
    w2467.S3.reg .rsp == some (.ptr 0 24) && loadSym w2467.S3.mem 0 24 8 == .retAddr &&
    writesWithin w2467.S3 [(0, 24, 32)] && w2467.S3.regions == [5456]) = true := by
  decide +kernel

theorem w2472_ok : (keeps w2472.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w2472.S0.reg .rbx == some (.load 0 5400 8) && w2472.S0.reg .rbp == some (.load 0 5440 8) &&
    w2472.S0.reg .rsp == some (.ptr 0 5456) && w2472.S0.reg .r12 == some (.load 0 5408 8) &&
    w2472.S0.reg .r13 == some (.load 0 5416 8) && w2472.S0.reg .r14 == some (.load 0 5424 8) &&
    w2472.S0.reg .r15 == some (.load 0 5432 8) && w2472.S0.mem == [] && w2472.S0.regions == [5456] &&
    keeps w2472.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2472.S1.reg .rdi == some (.load 0 1096 8) && w2472.S1.reg .rbp == some (.ptr 0 376) &&
    w2472.S1.reg .rsp == some (.ptr 0 24) && loadSym w2472.S1.mem 0 24 8 == .retAddr &&
    writesWithin w2472.S1 [(0, 24, 32)] && w2472.S1.regions == [5456] &&
    keeps w2472.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2472.S2.reg .rdi == some (.load 0 312 8) && w2472.S2.reg .rbp == some (.ptr 0 376) &&
    w2472.S2.reg .rsp == some (.ptr 0 24) && loadSym w2472.S2.mem 0 24 8 == .retAddr &&
    writesWithin w2472.S2 [(0, 24, 32)] && w2472.S2.regions == [5456]) = true := by
  decide +kernel

theorem w2477_ok : (keeps w2477.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w2477.S0.reg .rbx == some (.load 0 5400 8) && w2477.S0.reg .rbp == some (.load 0 5440 8) &&
    w2477.S0.reg .rsp == some (.ptr 0 5456) && w2477.S0.reg .r12 == some (.load 0 5408 8) &&
    w2477.S0.reg .r13 == some (.load 0 5416 8) && w2477.S0.reg .r14 == some (.load 0 5424 8) &&
    w2477.S0.reg .r15 == some (.load 0 5432 8) && w2477.S0.mem == [] && w2477.S0.regions == [5456] &&
    keeps w2477.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w2477.S1.reg .rdi == some (.load 0 1096 8) && w2477.S1.reg .rbp == some (.ptr 0 376) &&
    w2477.S1.reg .rsp == some (.ptr 0 24) && loadSym w2477.S1.mem 0 24 8 == .retAddr &&
    writesWithin w2477.S1 [(0, 24, 32)] && w2477.S1.regions == [5456]) = true := by
  decide +kernel

theorem w2482_ok : (keeps w2482.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w2482.S0.reg .rbx == some (.load 0 5400 8) && w2482.S0.reg .rbp == some (.load 0 5440 8) &&
    w2482.S0.reg .rsp == some (.ptr 0 5456) && w2482.S0.reg .r12 == some (.load 0 5408 8) &&
    w2482.S0.reg .r13 == some (.load 0 5416 8) && w2482.S0.reg .r14 == some (.load 0 5424 8) &&
    w2482.S0.reg .r15 == some (.load 0 5432 8) && w2482.S0.mem == [] && w2482.S0.regions == [5456]) = true := by
  decide +kernel

end

end X86.Pilot.StackOpenWalksW15
