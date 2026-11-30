module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym

/-!
# `stack_open::open`: the walks from directives 1455 to 1500

From `scripts/walkgen.py Stack_open_open` (its draft's walks starting in this range, the cuts of the whole function).
Region 0 is the stack, 5456 bytes up to the return address's end (the body's RSP, `B m`, at 32), each walk's decided
check (`wI_ok`) its leaves' registers, writes and regions.
-/

namespace X86.Pilot.StackOpenWalksW8

open X86.Sym X86.Code.F.Stack_open_open

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w1455` from directive 1455, `.LStack_open_open_160:`; regions 1 at `.reg .r14` -8, 2 at `.load 0 304 8`. -/
def S1455 : SState := (((init [5456, 16, 64] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r14) 1 8).withAlias
    (.load 0 304 8) 2 0
/-- Walk `w1460` from directive 1460, `.LStack_open_open_162:`; regions 1 at `.load 0 304 8`. -/
def S1460 : SState := ((init [5456, 64] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 304 8) 1 0
/-- Walk `w1469` from directive 1469, `.LStack_open_open_165:`; regions 1 at `.load 0 304 8`. -/
def S1469 : SState := ((init [5456, 64] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 304 8) 1 0
/-- Walk `w1475` from directive 1475, `.LStack_open_open_167:`; regions 1 at `.reg .r14` -8, 2 at `.load 0 304 8`. -/
def S1475 : SState := (((init [5456, 16, 64] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r14) 1 8).withAlias
    (.load 0 304 8) 2 0
/-- Walk `w1480` from directive 1480, `.LStack_open_open_169:`; regions 1 at `.load 0 304 8`. -/
def S1480 : SState := ((init [5456, 64] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 304 8) 1 0
/-- Walk `w1489` from directive 1489, `.LStack_open_open_172:`; regions 1 at `.load 0 304 8`. -/
def S1489 : SState := ((init [5456, 64] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 304 8) 1 0
/-- Walk `w1495` from directive 1495, `.LStack_open_open_174:`; regions 1 at `.reg .r14` -56, 2 at `.load 0 304
8`. -/
def S1495 : SState := (((init [5456, 64, 64] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r14) 1 56).withAlias
    (.load 0 304 8) 2 0
/-- Walk `w1500` from directive 1500, `.LStack_open_open_176:`; regions 1 at `.reg .r14` -32, 2 at `.load 0 304
8`. -/
def S1500 : SState := (((init [5456, 40, 64] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r14) 1 32).withAlias
    (.load 0 304 8) 2 0

sym_walk w1455 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1455 S1455
sym_walk w1460 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1460 S1460
sym_walk w1469 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1469 S1469
sym_walk w1475 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1475 S1475
sym_walk w1480 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1480 S1480
sym_walk w1489 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1489 S1489
sym_walk w1495 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1495 S1495
sym_walk w1500 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1500 S1500

theorem w1455_ok : (keeps w1455.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1455.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1455.S0.reg .rsp == some (.ptr 0 32) &&
    w1455.S0.reg .r14 == some (.bin .add .W64 (.lit 40) (.reg .r14)) && w1455.S0.mem == [] &&
    w1455.S0.regions == [5456, 16, 64] &&
    keeps w1455.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1455.S1.reg .rax == some (.bin .add .W64 (.reg .r15) (.lit 256)) && w1455.S1.reg .rbx == some (.lit 0) &&
    w1455.S1.reg .rbp == some (.ptr 0 376) && w1455.S1.reg .rsp == some (.ptr 0 32) &&
    w1455.S1.reg .r14 == some (.bin .add .W64 (.lit 40) (.reg .r14)) &&
    loadSym w1455.S1.mem 0 208 8 == .bin .add .W64 (.reg .r15) (.lit 256) &&
    loadSym w1455.S1.mem 0 176 8 == .bin .sub .W64 (.load 0 320 8) (.lit 1) &&
    loadSym w1455.S1.mem 0 680 8 == .load 2 24 8 && loadSym w1455.S1.mem 0 672 8 == .load 2 16 8 &&
    loadSym w1455.S1.mem 0 664 8 == .load 2 8 8 && loadSym w1455.S1.mem 0 656 8 == .load 2 0 8 &&
    loadSym w1455.S1.mem 0 712 8 == .load 2 56 8 && loadSym w1455.S1.mem 0 704 8 == .load 2 48 8 &&
    loadSym w1455.S1.mem 0 696 8 == .load 2 40 8 && loadSym w1455.S1.mem 0 688 8 == .load 2 32 8 &&
    loadSym w1455.S1.mem 0 80 8 == .bin .shl .W64 (.load 0 80 8) (.lit 6) &&
    writesWithin w1455.S1 [(0, 80, 88), (0, 176, 184), (0, 208, 216), (0, 656, 720)] &&
    w1455.S1.regions == [5456, 16, 64] &&
    keeps w1455.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1455.S2.reg .rbx == some (.load 0 400 8) && w1455.S2.reg .rdi == some (.load 0 472 8) &&
    w1455.S2.reg .rsp == some (.ptr 0 24) && w1455.S2.reg .r14 == some (.bin .add .W64 (.lit 40) (.reg .r14)) &&
    loadSym w1455.S2.mem 0 24 8 == .retAddr && writesWithin w1455.S2 [(0, 24, 32)] &&
    w1455.S2.regions == [5456, 16, 64] &&
    keeps w1455.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1455.S3.reg .rbx == some (.load 0 400 8) && w1455.S3.reg .rdi == some (.load 0 448 8) &&
    w1455.S3.reg .rsp == some (.ptr 0 24) && w1455.S3.reg .r14 == some (.bin .add .W64 (.lit 40) (.reg .r14)) &&
    loadSym w1455.S3.mem 0 24 8 == .retAddr && writesWithin w1455.S3 [(0, 24, 32)] &&
    w1455.S3.regions == [5456, 16, 64] &&
    keeps w1455.S4 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1455.S4.reg .rbx == some (.load 0 400 8) && w1455.S4.reg .rdi == some (.ptr 0 488) &&
    w1455.S4.reg .rsp == some (.ptr 0 24) && w1455.S4.reg .r14 == some (.bin .add .W64 (.lit 40) (.reg .r14)) &&
    loadSym w1455.S4.mem 0 24 8 == .retAddr && writesWithin w1455.S4 [(0, 24, 32)] &&
    w1455.S4.regions == [5456, 16, 64] &&
    keeps w1455.S5 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1455.S5.reg .rbx == some (.load 0 400 8) && w1455.S5.reg .rdi == some (.load 0 424 8) &&
    w1455.S5.reg .rsp == some (.ptr 0 24) && w1455.S5.reg .r14 == some (.bin .add .W64 (.lit 40) (.reg .r14)) &&
    loadSym w1455.S5.mem 0 24 8 == .retAddr && writesWithin w1455.S5 [(0, 24, 32)] &&
    w1455.S5.regions == [5456, 16, 64] &&
    keeps w1455.S6 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1455.S6.reg .rbx == some (.load 0 400 8) && w1455.S6.reg .rdi == some (.load 0 392 8) &&
    w1455.S6.reg .rsp == some (.ptr 0 24) && w1455.S6.reg .r14 == some (.bin .add .W64 (.lit 40) (.reg .r14)) &&
    loadSym w1455.S6.mem 0 24 8 == .retAddr && writesWithin w1455.S6 [(0, 24, 32)] &&
    w1455.S6.regions == [5456, 16, 64] &&
    keeps w1455.S7 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1455.S7.reg .rbx == some (.load 0 400 8) && w1455.S7.reg .rsp == some (.ptr 0 32) &&
    w1455.S7.reg .r14 == some (.bin .add .W64 (.lit 56) (.load 0 392 8)) && w1455.S7.mem == [] &&
    w1455.S7.regions == [5456, 16, 64] &&
    keeps w1455.S8 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1455.S8.reg .rbx == some (.load 0 376 8) && w1455.S8.reg .rdi == some (.load 0 368 8) &&
    w1455.S8.reg .rsp == some (.ptr 0 24) && w1455.S8.reg .r14 == some (.bin .add .W64 (.lit 40) (.reg .r14)) &&
    loadSym w1455.S8.mem 0 24 8 == .retAddr && writesWithin w1455.S8 [(0, 24, 32)] &&
    w1455.S8.regions == [5456, 16, 64] &&
    keeps w1455.S9 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1455.S9.reg .rbx == some (.load 0 376 8) && w1455.S9.reg .rsp == some (.ptr 0 32) &&
    w1455.S9.reg .r14 == some (.bin .add .W64 (.lit 8) (.load 0 368 8)) && w1455.S9.mem == [] &&
    w1455.S9.regions == [5456, 16, 64] &&
    keeps w1455.S10 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1455.S10.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1455.S10.reg .rdi == some (.load 0 344 8) &&
    w1455.S10.reg .rsp == some (.ptr 0 24) && w1455.S10.reg .r14 == some (.bin .add .W64 (.lit 40) (.reg .r14)) &&
    loadSym w1455.S10.mem 0 24 8 == .retAddr && writesWithin w1455.S10 [(0, 24, 32)] &&
    w1455.S10.regions == [5456, 16, 64] && csOk w1455.S11 &&
    keeps w1455.S11 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1455.S11.reg .rdi == some (.load 1 8 8) &&
    w1455.S11.reg .rsp == some (.ptr 0 24) && loadSym w1455.S11.mem 0 24 8 == .retAddr &&
    writesWithin w1455.S11 [(0, 24, 32)] && w1455.S11.regions == [5456, 16, 64]) = true := by
  decide +kernel

theorem w1460_ok : (keeps w1460.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1460.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1460.S0.reg .rsp == some (.ptr 0 32) &&
    w1460.S0.reg .r14 == some (.bin .add .W64 (.lit 40) (.reg .r14)) && w1460.S0.mem == [] &&
    w1460.S0.regions == [5456, 64] &&
    keeps w1460.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1460.S1.reg .rax == some (.bin .add .W64 (.reg .r15) (.lit 256)) && w1460.S1.reg .rbx == some (.lit 0) &&
    w1460.S1.reg .rbp == some (.ptr 0 376) && w1460.S1.reg .rsp == some (.ptr 0 32) &&
    w1460.S1.reg .r14 == some (.bin .add .W64 (.lit 40) (.reg .r14)) &&
    loadSym w1460.S1.mem 0 208 8 == .bin .add .W64 (.reg .r15) (.lit 256) &&
    loadSym w1460.S1.mem 0 176 8 == .bin .sub .W64 (.load 0 320 8) (.lit 1) &&
    loadSym w1460.S1.mem 0 680 8 == .load 1 24 8 && loadSym w1460.S1.mem 0 672 8 == .load 1 16 8 &&
    loadSym w1460.S1.mem 0 664 8 == .load 1 8 8 && loadSym w1460.S1.mem 0 656 8 == .load 1 0 8 &&
    loadSym w1460.S1.mem 0 712 8 == .load 1 56 8 && loadSym w1460.S1.mem 0 704 8 == .load 1 48 8 &&
    loadSym w1460.S1.mem 0 696 8 == .load 1 40 8 && loadSym w1460.S1.mem 0 688 8 == .load 1 32 8 &&
    loadSym w1460.S1.mem 0 80 8 == .bin .shl .W64 (.load 0 80 8) (.lit 6) &&
    writesWithin w1460.S1 [(0, 80, 88), (0, 176, 184), (0, 208, 216), (0, 656, 720)] &&
    w1460.S1.regions == [5456, 64] &&
    keeps w1460.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1460.S2.reg .rbx == some (.load 0 400 8) && w1460.S2.reg .rdi == some (.load 0 472 8) &&
    w1460.S2.reg .rsp == some (.ptr 0 24) && w1460.S2.reg .r14 == some (.bin .add .W64 (.lit 40) (.reg .r14)) &&
    loadSym w1460.S2.mem 0 24 8 == .retAddr && writesWithin w1460.S2 [(0, 24, 32)] &&
    w1460.S2.regions == [5456, 64] &&
    keeps w1460.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1460.S3.reg .rbx == some (.load 0 400 8) && w1460.S3.reg .rdi == some (.load 0 448 8) &&
    w1460.S3.reg .rsp == some (.ptr 0 24) && w1460.S3.reg .r14 == some (.bin .add .W64 (.lit 40) (.reg .r14)) &&
    loadSym w1460.S3.mem 0 24 8 == .retAddr && writesWithin w1460.S3 [(0, 24, 32)] &&
    w1460.S3.regions == [5456, 64] &&
    keeps w1460.S4 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1460.S4.reg .rbx == some (.load 0 400 8) && w1460.S4.reg .rdi == some (.ptr 0 488) &&
    w1460.S4.reg .rsp == some (.ptr 0 24) && w1460.S4.reg .r14 == some (.bin .add .W64 (.lit 40) (.reg .r14)) &&
    loadSym w1460.S4.mem 0 24 8 == .retAddr && writesWithin w1460.S4 [(0, 24, 32)] &&
    w1460.S4.regions == [5456, 64] &&
    keeps w1460.S5 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1460.S5.reg .rbx == some (.load 0 400 8) && w1460.S5.reg .rdi == some (.load 0 424 8) &&
    w1460.S5.reg .rsp == some (.ptr 0 24) && w1460.S5.reg .r14 == some (.bin .add .W64 (.lit 40) (.reg .r14)) &&
    loadSym w1460.S5.mem 0 24 8 == .retAddr && writesWithin w1460.S5 [(0, 24, 32)] &&
    w1460.S5.regions == [5456, 64] &&
    keeps w1460.S6 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1460.S6.reg .rbx == some (.load 0 400 8) && w1460.S6.reg .rdi == some (.load 0 392 8) &&
    w1460.S6.reg .rsp == some (.ptr 0 24) && w1460.S6.reg .r14 == some (.bin .add .W64 (.lit 40) (.reg .r14)) &&
    loadSym w1460.S6.mem 0 24 8 == .retAddr && writesWithin w1460.S6 [(0, 24, 32)] &&
    w1460.S6.regions == [5456, 64] &&
    keeps w1460.S7 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1460.S7.reg .rbx == some (.load 0 400 8) && w1460.S7.reg .rsp == some (.ptr 0 32) &&
    w1460.S7.reg .r14 == some (.bin .add .W64 (.lit 56) (.load 0 392 8)) && w1460.S7.mem == [] &&
    w1460.S7.regions == [5456, 64] &&
    keeps w1460.S8 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1460.S8.reg .rbx == some (.load 0 376 8) && w1460.S8.reg .rdi == some (.load 0 368 8) &&
    w1460.S8.reg .rsp == some (.ptr 0 24) && w1460.S8.reg .r14 == some (.bin .add .W64 (.lit 40) (.reg .r14)) &&
    loadSym w1460.S8.mem 0 24 8 == .retAddr && writesWithin w1460.S8 [(0, 24, 32)] &&
    w1460.S8.regions == [5456, 64] &&
    keeps w1460.S9 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1460.S9.reg .rbx == some (.load 0 376 8) && w1460.S9.reg .rsp == some (.ptr 0 32) &&
    w1460.S9.reg .r14 == some (.bin .add .W64 (.lit 8) (.load 0 368 8)) && w1460.S9.mem == [] &&
    w1460.S9.regions == [5456, 64] &&
    keeps w1460.S10 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1460.S10.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1460.S10.reg .rdi == some (.load 0 344 8) &&
    w1460.S10.reg .rsp == some (.ptr 0 24) && w1460.S10.reg .r14 == some (.bin .add .W64 (.lit 40) (.reg .r14)) &&
    loadSym w1460.S10.mem 0 24 8 == .retAddr && writesWithin w1460.S10 [(0, 24, 32)] &&
    w1460.S10.regions == [5456, 64]) = true := by
  decide +kernel

theorem w1469_ok : (keeps w1469.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1469.S0.reg .rax == some (.bin .add .W64 (.reg .r15) (.lit 256)) && w1469.S0.reg .rbx == some (.lit 0) &&
    w1469.S0.reg .rbp == some (.ptr 0 376) && w1469.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w1469.S0.mem 0 208 8 == .bin .add .W64 (.reg .r15) (.lit 256) &&
    loadSym w1469.S0.mem 0 176 8 == .bin .sub .W64 (.load 0 320 8) (.lit 1) &&
    loadSym w1469.S0.mem 0 680 8 == .load 1 24 8 && loadSym w1469.S0.mem 0 672 8 == .load 1 16 8 &&
    loadSym w1469.S0.mem 0 664 8 == .load 1 8 8 && loadSym w1469.S0.mem 0 656 8 == .load 1 0 8 &&
    loadSym w1469.S0.mem 0 712 8 == .load 1 56 8 && loadSym w1469.S0.mem 0 704 8 == .load 1 48 8 &&
    loadSym w1469.S0.mem 0 696 8 == .load 1 40 8 && loadSym w1469.S0.mem 0 688 8 == .load 1 32 8 &&
    loadSym w1469.S0.mem 0 80 8 == .bin .shl .W64 (.load 0 80 8) (.lit 6) &&
    writesWithin w1469.S0 [(0, 80, 88), (0, 176, 184), (0, 208, 216), (0, 656, 720)] &&
    w1469.S0.regions == [5456, 64] &&
    keeps w1469.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1469.S1.reg .rbx == some (.load 0 400 8) && w1469.S1.reg .rdi == some (.load 0 472 8) &&
    w1469.S1.reg .rsp == some (.ptr 0 24) && loadSym w1469.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1469.S1 [(0, 24, 32)] && w1469.S1.regions == [5456, 64] &&
    keeps w1469.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1469.S2.reg .rbx == some (.load 0 400 8) && w1469.S2.reg .rdi == some (.load 0 448 8) &&
    w1469.S2.reg .rsp == some (.ptr 0 24) && loadSym w1469.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1469.S2 [(0, 24, 32)] && w1469.S2.regions == [5456, 64] &&
    keeps w1469.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1469.S3.reg .rbx == some (.load 0 400 8) && w1469.S3.reg .rdi == some (.ptr 0 488) &&
    w1469.S3.reg .rsp == some (.ptr 0 24) && loadSym w1469.S3.mem 0 24 8 == .retAddr &&
    writesWithin w1469.S3 [(0, 24, 32)] && w1469.S3.regions == [5456, 64] &&
    keeps w1469.S4 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1469.S4.reg .rbx == some (.load 0 400 8) && w1469.S4.reg .rdi == some (.load 0 424 8) &&
    w1469.S4.reg .rsp == some (.ptr 0 24) && loadSym w1469.S4.mem 0 24 8 == .retAddr &&
    writesWithin w1469.S4 [(0, 24, 32)] && w1469.S4.regions == [5456, 64] &&
    keeps w1469.S5 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1469.S5.reg .rbx == some (.load 0 400 8) && w1469.S5.reg .rdi == some (.load 0 392 8) &&
    w1469.S5.reg .rsp == some (.ptr 0 24) && loadSym w1469.S5.mem 0 24 8 == .retAddr &&
    writesWithin w1469.S5 [(0, 24, 32)] && w1469.S5.regions == [5456, 64] &&
    keeps w1469.S6 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1469.S6.reg .rbx == some (.load 0 400 8) && w1469.S6.reg .rsp == some (.ptr 0 32) &&
    w1469.S6.reg .r14 == some (.bin .add .W64 (.lit 56) (.load 0 392 8)) && w1469.S6.mem == [] &&
    w1469.S6.regions == [5456, 64] &&
    keeps w1469.S7 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1469.S7.reg .rbx == some (.load 0 376 8) && w1469.S7.reg .rdi == some (.load 0 368 8) &&
    w1469.S7.reg .rsp == some (.ptr 0 24) && loadSym w1469.S7.mem 0 24 8 == .retAddr &&
    writesWithin w1469.S7 [(0, 24, 32)] && w1469.S7.regions == [5456, 64] &&
    keeps w1469.S8 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1469.S8.reg .rbx == some (.load 0 376 8) && w1469.S8.reg .rsp == some (.ptr 0 32) &&
    w1469.S8.reg .r14 == some (.bin .add .W64 (.lit 8) (.load 0 368 8)) && w1469.S8.mem == [] &&
    w1469.S8.regions == [5456, 64]) = true := by
  decide +kernel

theorem w1475_ok : (keeps w1475.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1475.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1475.S0.reg .rsp == some (.ptr 0 32) &&
    w1475.S0.reg .r14 == some (.bin .add .W64 (.lit 1048) (.reg .r14)) && w1475.S0.mem == [] &&
    w1475.S0.regions == [5456, 16, 64] &&
    keeps w1475.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1475.S1.reg .rax == some (.bin .add .W64 (.reg .r15) (.lit 256)) && w1475.S1.reg .rbx == some (.lit 0) &&
    w1475.S1.reg .rbp == some (.ptr 0 376) && w1475.S1.reg .rsp == some (.ptr 0 32) &&
    w1475.S1.reg .r14 == some (.bin .add .W64 (.lit 1048) (.reg .r14)) &&
    loadSym w1475.S1.mem 0 208 8 == .bin .add .W64 (.reg .r15) (.lit 256) &&
    loadSym w1475.S1.mem 0 176 8 == .bin .sub .W64 (.load 0 320 8) (.lit 1) &&
    loadSym w1475.S1.mem 0 680 8 == .load 2 24 8 && loadSym w1475.S1.mem 0 672 8 == .load 2 16 8 &&
    loadSym w1475.S1.mem 0 664 8 == .load 2 8 8 && loadSym w1475.S1.mem 0 656 8 == .load 2 0 8 &&
    loadSym w1475.S1.mem 0 712 8 == .load 2 56 8 && loadSym w1475.S1.mem 0 704 8 == .load 2 48 8 &&
    loadSym w1475.S1.mem 0 696 8 == .load 2 40 8 && loadSym w1475.S1.mem 0 688 8 == .load 2 32 8 &&
    loadSym w1475.S1.mem 0 80 8 == .bin .shl .W64 (.load 0 80 8) (.lit 6) &&
    writesWithin w1475.S1 [(0, 80, 88), (0, 176, 184), (0, 208, 216), (0, 656, 720)] &&
    w1475.S1.regions == [5456, 16, 64] &&
    keeps w1475.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1475.S2.reg .rbx == some (.load 0 400 8) && w1475.S2.reg .rdi == some (.load 0 472 8) &&
    w1475.S2.reg .rsp == some (.ptr 0 24) && w1475.S2.reg .r14 == some (.bin .add .W64 (.lit 1048) (.reg .r14)) &&
    loadSym w1475.S2.mem 0 24 8 == .retAddr && writesWithin w1475.S2 [(0, 24, 32)] &&
    w1475.S2.regions == [5456, 16, 64] &&
    keeps w1475.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1475.S3.reg .rbx == some (.load 0 400 8) && w1475.S3.reg .rdi == some (.load 0 448 8) &&
    w1475.S3.reg .rsp == some (.ptr 0 24) && w1475.S3.reg .r14 == some (.bin .add .W64 (.lit 1048) (.reg .r14)) &&
    loadSym w1475.S3.mem 0 24 8 == .retAddr && writesWithin w1475.S3 [(0, 24, 32)] &&
    w1475.S3.regions == [5456, 16, 64] &&
    keeps w1475.S4 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1475.S4.reg .rbx == some (.load 0 400 8) && w1475.S4.reg .rdi == some (.ptr 0 488) &&
    w1475.S4.reg .rsp == some (.ptr 0 24) && w1475.S4.reg .r14 == some (.bin .add .W64 (.lit 1048) (.reg .r14)) &&
    loadSym w1475.S4.mem 0 24 8 == .retAddr && writesWithin w1475.S4 [(0, 24, 32)] &&
    w1475.S4.regions == [5456, 16, 64] &&
    keeps w1475.S5 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1475.S5.reg .rbx == some (.load 0 400 8) && w1475.S5.reg .rdi == some (.load 0 424 8) &&
    w1475.S5.reg .rsp == some (.ptr 0 24) && w1475.S5.reg .r14 == some (.bin .add .W64 (.lit 1048) (.reg .r14)) &&
    loadSym w1475.S5.mem 0 24 8 == .retAddr && writesWithin w1475.S5 [(0, 24, 32)] &&
    w1475.S5.regions == [5456, 16, 64] &&
    keeps w1475.S6 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1475.S6.reg .rbx == some (.load 0 400 8) && w1475.S6.reg .rdi == some (.load 0 392 8) &&
    w1475.S6.reg .rsp == some (.ptr 0 24) && w1475.S6.reg .r14 == some (.bin .add .W64 (.lit 1048) (.reg .r14)) &&
    loadSym w1475.S6.mem 0 24 8 == .retAddr && writesWithin w1475.S6 [(0, 24, 32)] &&
    w1475.S6.regions == [5456, 16, 64] &&
    keeps w1475.S7 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1475.S7.reg .rbx == some (.load 0 400 8) && w1475.S7.reg .rsp == some (.ptr 0 32) &&
    w1475.S7.reg .r14 == some (.bin .add .W64 (.lit 56) (.load 0 392 8)) && w1475.S7.mem == [] &&
    w1475.S7.regions == [5456, 16, 64] &&
    keeps w1475.S8 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1475.S8.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1475.S8.reg .rdi == some (.load 0 368 8) &&
    w1475.S8.reg .rsp == some (.ptr 0 24) && w1475.S8.reg .r14 == some (.bin .add .W64 (.lit 1048) (.reg .r14)) &&
    loadSym w1475.S8.mem 0 24 8 == .retAddr && writesWithin w1475.S8 [(0, 24, 32)] &&
    w1475.S8.regions == [5456, 16, 64] && csOk w1475.S9 &&
    keeps w1475.S9 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1475.S9.reg .rdi == some (.load 1 8 8) &&
    w1475.S9.reg .rsp == some (.ptr 0 24) && loadSym w1475.S9.mem 0 24 8 == .retAddr &&
    writesWithin w1475.S9 [(0, 24, 32)] && w1475.S9.regions == [5456, 16, 64]) = true := by
  decide +kernel

theorem w1480_ok : (keeps w1480.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1480.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1480.S0.reg .rsp == some (.ptr 0 32) &&
    w1480.S0.reg .r14 == some (.bin .add .W64 (.lit 1048) (.reg .r14)) && w1480.S0.mem == [] &&
    w1480.S0.regions == [5456, 64] &&
    keeps w1480.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1480.S1.reg .rax == some (.bin .add .W64 (.reg .r15) (.lit 256)) && w1480.S1.reg .rbx == some (.lit 0) &&
    w1480.S1.reg .rbp == some (.ptr 0 376) && w1480.S1.reg .rsp == some (.ptr 0 32) &&
    w1480.S1.reg .r14 == some (.bin .add .W64 (.lit 1048) (.reg .r14)) &&
    loadSym w1480.S1.mem 0 208 8 == .bin .add .W64 (.reg .r15) (.lit 256) &&
    loadSym w1480.S1.mem 0 176 8 == .bin .sub .W64 (.load 0 320 8) (.lit 1) &&
    loadSym w1480.S1.mem 0 680 8 == .load 1 24 8 && loadSym w1480.S1.mem 0 672 8 == .load 1 16 8 &&
    loadSym w1480.S1.mem 0 664 8 == .load 1 8 8 && loadSym w1480.S1.mem 0 656 8 == .load 1 0 8 &&
    loadSym w1480.S1.mem 0 712 8 == .load 1 56 8 && loadSym w1480.S1.mem 0 704 8 == .load 1 48 8 &&
    loadSym w1480.S1.mem 0 696 8 == .load 1 40 8 && loadSym w1480.S1.mem 0 688 8 == .load 1 32 8 &&
    loadSym w1480.S1.mem 0 80 8 == .bin .shl .W64 (.load 0 80 8) (.lit 6) &&
    writesWithin w1480.S1 [(0, 80, 88), (0, 176, 184), (0, 208, 216), (0, 656, 720)] &&
    w1480.S1.regions == [5456, 64] &&
    keeps w1480.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1480.S2.reg .rbx == some (.load 0 400 8) && w1480.S2.reg .rdi == some (.load 0 472 8) &&
    w1480.S2.reg .rsp == some (.ptr 0 24) && w1480.S2.reg .r14 == some (.bin .add .W64 (.lit 1048) (.reg .r14)) &&
    loadSym w1480.S2.mem 0 24 8 == .retAddr && writesWithin w1480.S2 [(0, 24, 32)] &&
    w1480.S2.regions == [5456, 64] &&
    keeps w1480.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1480.S3.reg .rbx == some (.load 0 400 8) && w1480.S3.reg .rdi == some (.load 0 448 8) &&
    w1480.S3.reg .rsp == some (.ptr 0 24) && w1480.S3.reg .r14 == some (.bin .add .W64 (.lit 1048) (.reg .r14)) &&
    loadSym w1480.S3.mem 0 24 8 == .retAddr && writesWithin w1480.S3 [(0, 24, 32)] &&
    w1480.S3.regions == [5456, 64] &&
    keeps w1480.S4 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1480.S4.reg .rbx == some (.load 0 400 8) && w1480.S4.reg .rdi == some (.ptr 0 488) &&
    w1480.S4.reg .rsp == some (.ptr 0 24) && w1480.S4.reg .r14 == some (.bin .add .W64 (.lit 1048) (.reg .r14)) &&
    loadSym w1480.S4.mem 0 24 8 == .retAddr && writesWithin w1480.S4 [(0, 24, 32)] &&
    w1480.S4.regions == [5456, 64] &&
    keeps w1480.S5 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1480.S5.reg .rbx == some (.load 0 400 8) && w1480.S5.reg .rdi == some (.load 0 424 8) &&
    w1480.S5.reg .rsp == some (.ptr 0 24) && w1480.S5.reg .r14 == some (.bin .add .W64 (.lit 1048) (.reg .r14)) &&
    loadSym w1480.S5.mem 0 24 8 == .retAddr && writesWithin w1480.S5 [(0, 24, 32)] &&
    w1480.S5.regions == [5456, 64] &&
    keeps w1480.S6 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1480.S6.reg .rbx == some (.load 0 400 8) && w1480.S6.reg .rdi == some (.load 0 392 8) &&
    w1480.S6.reg .rsp == some (.ptr 0 24) && w1480.S6.reg .r14 == some (.bin .add .W64 (.lit 1048) (.reg .r14)) &&
    loadSym w1480.S6.mem 0 24 8 == .retAddr && writesWithin w1480.S6 [(0, 24, 32)] &&
    w1480.S6.regions == [5456, 64] &&
    keeps w1480.S7 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1480.S7.reg .rbx == some (.load 0 400 8) && w1480.S7.reg .rsp == some (.ptr 0 32) &&
    w1480.S7.reg .r14 == some (.bin .add .W64 (.lit 56) (.load 0 392 8)) && w1480.S7.mem == [] &&
    w1480.S7.regions == [5456, 64] &&
    keeps w1480.S8 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1480.S8.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1480.S8.reg .rdi == some (.load 0 368 8) &&
    w1480.S8.reg .rsp == some (.ptr 0 24) && w1480.S8.reg .r14 == some (.bin .add .W64 (.lit 1048) (.reg .r14)) &&
    loadSym w1480.S8.mem 0 24 8 == .retAddr && writesWithin w1480.S8 [(0, 24, 32)] &&
    w1480.S8.regions == [5456, 64]) = true := by
  decide +kernel

theorem w1489_ok : (keeps w1489.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1489.S0.reg .rax == some (.bin .add .W64 (.reg .r15) (.lit 256)) && w1489.S0.reg .rbx == some (.lit 0) &&
    w1489.S0.reg .rbp == some (.ptr 0 376) && w1489.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w1489.S0.mem 0 208 8 == .bin .add .W64 (.reg .r15) (.lit 256) &&
    loadSym w1489.S0.mem 0 176 8 == .bin .sub .W64 (.load 0 320 8) (.lit 1) &&
    loadSym w1489.S0.mem 0 680 8 == .load 1 24 8 && loadSym w1489.S0.mem 0 672 8 == .load 1 16 8 &&
    loadSym w1489.S0.mem 0 664 8 == .load 1 8 8 && loadSym w1489.S0.mem 0 656 8 == .load 1 0 8 &&
    loadSym w1489.S0.mem 0 712 8 == .load 1 56 8 && loadSym w1489.S0.mem 0 704 8 == .load 1 48 8 &&
    loadSym w1489.S0.mem 0 696 8 == .load 1 40 8 && loadSym w1489.S0.mem 0 688 8 == .load 1 32 8 &&
    loadSym w1489.S0.mem 0 80 8 == .bin .shl .W64 (.load 0 80 8) (.lit 6) &&
    writesWithin w1489.S0 [(0, 80, 88), (0, 176, 184), (0, 208, 216), (0, 656, 720)] &&
    w1489.S0.regions == [5456, 64] &&
    keeps w1489.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1489.S1.reg .rbx == some (.load 0 400 8) && w1489.S1.reg .rdi == some (.load 0 472 8) &&
    w1489.S1.reg .rsp == some (.ptr 0 24) && loadSym w1489.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1489.S1 [(0, 24, 32)] && w1489.S1.regions == [5456, 64] &&
    keeps w1489.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1489.S2.reg .rbx == some (.load 0 400 8) && w1489.S2.reg .rdi == some (.load 0 448 8) &&
    w1489.S2.reg .rsp == some (.ptr 0 24) && loadSym w1489.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1489.S2 [(0, 24, 32)] && w1489.S2.regions == [5456, 64] &&
    keeps w1489.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1489.S3.reg .rbx == some (.load 0 400 8) && w1489.S3.reg .rdi == some (.ptr 0 488) &&
    w1489.S3.reg .rsp == some (.ptr 0 24) && loadSym w1489.S3.mem 0 24 8 == .retAddr &&
    writesWithin w1489.S3 [(0, 24, 32)] && w1489.S3.regions == [5456, 64] &&
    keeps w1489.S4 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1489.S4.reg .rbx == some (.load 0 400 8) && w1489.S4.reg .rdi == some (.load 0 424 8) &&
    w1489.S4.reg .rsp == some (.ptr 0 24) && loadSym w1489.S4.mem 0 24 8 == .retAddr &&
    writesWithin w1489.S4 [(0, 24, 32)] && w1489.S4.regions == [5456, 64] &&
    keeps w1489.S5 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1489.S5.reg .rbx == some (.load 0 400 8) && w1489.S5.reg .rdi == some (.load 0 392 8) &&
    w1489.S5.reg .rsp == some (.ptr 0 24) && loadSym w1489.S5.mem 0 24 8 == .retAddr &&
    writesWithin w1489.S5 [(0, 24, 32)] && w1489.S5.regions == [5456, 64] &&
    keeps w1489.S6 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1489.S6.reg .rbx == some (.load 0 400 8) && w1489.S6.reg .rsp == some (.ptr 0 32) &&
    w1489.S6.reg .r14 == some (.bin .add .W64 (.lit 56) (.load 0 392 8)) && w1489.S6.mem == [] &&
    w1489.S6.regions == [5456, 64]) = true := by
  decide +kernel

theorem w1495_ok : (keeps w1495.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1495.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1495.S0.reg .rsp == some (.ptr 0 32) &&
    w1495.S0.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) && w1495.S0.mem == [] &&
    w1495.S0.regions == [5456, 64, 64] &&
    keeps w1495.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1495.S1.reg .rax == some (.bin .add .W64 (.reg .r15) (.lit 256)) && w1495.S1.reg .rbx == some (.lit 0) &&
    w1495.S1.reg .rbp == some (.ptr 0 376) && w1495.S1.reg .rsp == some (.ptr 0 32) &&
    w1495.S1.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1495.S1.mem 0 208 8 == .bin .add .W64 (.reg .r15) (.lit 256) &&
    loadSym w1495.S1.mem 0 176 8 == .bin .sub .W64 (.load 0 320 8) (.lit 1) &&
    loadSym w1495.S1.mem 0 680 8 == .load 2 24 8 && loadSym w1495.S1.mem 0 672 8 == .load 2 16 8 &&
    loadSym w1495.S1.mem 0 664 8 == .load 2 8 8 && loadSym w1495.S1.mem 0 656 8 == .load 2 0 8 &&
    loadSym w1495.S1.mem 0 712 8 == .load 2 56 8 && loadSym w1495.S1.mem 0 704 8 == .load 2 48 8 &&
    loadSym w1495.S1.mem 0 696 8 == .load 2 40 8 && loadSym w1495.S1.mem 0 688 8 == .load 2 32 8 &&
    loadSym w1495.S1.mem 0 80 8 == .bin .shl .W64 (.load 0 80 8) (.lit 6) &&
    writesWithin w1495.S1 [(0, 80, 88), (0, 176, 184), (0, 208, 216), (0, 656, 720)] &&
    w1495.S1.regions == [5456, 64, 64] &&
    keeps w1495.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1495.S2.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1495.S2.reg .rdi == some (.load 0 472 8) &&
    w1495.S2.reg .rsp == some (.ptr 0 24) && w1495.S2.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1495.S2.mem 0 24 8 == .retAddr && writesWithin w1495.S2 [(0, 24, 32)] &&
    w1495.S2.regions == [5456, 64, 64] &&
    keeps w1495.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1495.S3.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1495.S3.reg .rdi == some (.load 0 448 8) &&
    w1495.S3.reg .rsp == some (.ptr 0 24) && w1495.S3.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1495.S3.mem 0 24 8 == .retAddr && writesWithin w1495.S3 [(0, 24, 32)] &&
    w1495.S3.regions == [5456, 64, 64] &&
    keeps w1495.S4 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1495.S4.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1495.S4.reg .rdi == some (.ptr 0 488) &&
    w1495.S4.reg .rsp == some (.ptr 0 24) && w1495.S4.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1495.S4.mem 0 24 8 == .retAddr && writesWithin w1495.S4 [(0, 24, 32)] &&
    w1495.S4.regions == [5456, 64, 64] &&
    keeps w1495.S5 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1495.S5.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1495.S5.reg .rdi == some (.load 0 424 8) &&
    w1495.S5.reg .rsp == some (.ptr 0 24) && w1495.S5.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1495.S5.mem 0 24 8 == .retAddr && writesWithin w1495.S5 [(0, 24, 32)] &&
    w1495.S5.regions == [5456, 64, 64] &&
    keeps w1495.S6 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1495.S6.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1495.S6.reg .rdi == some (.load 0 392 8) &&
    w1495.S6.reg .rsp == some (.ptr 0 24) && w1495.S6.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1495.S6.mem 0 24 8 == .retAddr && writesWithin w1495.S6 [(0, 24, 32)] &&
    w1495.S6.regions == [5456, 64, 64] && csOk w1495.S7 &&
    keeps w1495.S7 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1495.S7.reg .rdi == some (.load 1 56 8) &&
    w1495.S7.reg .rsp == some (.ptr 0 24) && loadSym w1495.S7.mem 0 24 8 == .retAddr &&
    writesWithin w1495.S7 [(0, 24, 32)] && w1495.S7.regions == [5456, 64, 64] && csOk w1495.S8 &&
    keeps w1495.S8 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1495.S8.reg .rdi == some (.load 1 32 8) &&
    w1495.S8.reg .rsp == some (.ptr 0 24) && loadSym w1495.S8.mem 0 24 8 == .retAddr &&
    writesWithin w1495.S8 [(0, 24, 32)] && w1495.S8.regions == [5456, 64, 64] && csOk w1495.S9 &&
    keeps w1495.S9 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1495.S9.reg .rdi == some (.load 1 8 8) &&
    w1495.S9.reg .rsp == some (.ptr 0 24) && loadSym w1495.S9.mem 0 24 8 == .retAddr &&
    writesWithin w1495.S9 [(0, 24, 32)] && w1495.S9.regions == [5456, 64, 64]) = true := by
  decide +kernel

theorem w1500_ok : (keeps w1500.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1500.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1500.S0.reg .rsp == some (.ptr 0 32) &&
    w1500.S0.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) && w1500.S0.mem == [] &&
    w1500.S0.regions == [5456, 40, 64] &&
    keeps w1500.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1500.S1.reg .rax == some (.bin .add .W64 (.reg .r15) (.lit 256)) && w1500.S1.reg .rbx == some (.lit 0) &&
    w1500.S1.reg .rbp == some (.ptr 0 376) && w1500.S1.reg .rsp == some (.ptr 0 32) &&
    w1500.S1.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1500.S1.mem 0 208 8 == .bin .add .W64 (.reg .r15) (.lit 256) &&
    loadSym w1500.S1.mem 0 176 8 == .bin .sub .W64 (.load 0 320 8) (.lit 1) &&
    loadSym w1500.S1.mem 0 680 8 == .load 2 24 8 && loadSym w1500.S1.mem 0 672 8 == .load 2 16 8 &&
    loadSym w1500.S1.mem 0 664 8 == .load 2 8 8 && loadSym w1500.S1.mem 0 656 8 == .load 2 0 8 &&
    loadSym w1500.S1.mem 0 712 8 == .load 2 56 8 && loadSym w1500.S1.mem 0 704 8 == .load 2 48 8 &&
    loadSym w1500.S1.mem 0 696 8 == .load 2 40 8 && loadSym w1500.S1.mem 0 688 8 == .load 2 32 8 &&
    loadSym w1500.S1.mem 0 80 8 == .bin .shl .W64 (.load 0 80 8) (.lit 6) &&
    writesWithin w1500.S1 [(0, 80, 88), (0, 176, 184), (0, 208, 216), (0, 656, 720)] &&
    w1500.S1.regions == [5456, 40, 64] &&
    keeps w1500.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1500.S2.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1500.S2.reg .rdi == some (.load 0 472 8) &&
    w1500.S2.reg .rsp == some (.ptr 0 24) && w1500.S2.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1500.S2.mem 0 24 8 == .retAddr && writesWithin w1500.S2 [(0, 24, 32)] &&
    w1500.S2.regions == [5456, 40, 64] &&
    keeps w1500.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1500.S3.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1500.S3.reg .rdi == some (.load 0 448 8) &&
    w1500.S3.reg .rsp == some (.ptr 0 24) && w1500.S3.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1500.S3.mem 0 24 8 == .retAddr && writesWithin w1500.S3 [(0, 24, 32)] &&
    w1500.S3.regions == [5456, 40, 64] &&
    keeps w1500.S4 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1500.S4.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1500.S4.reg .rdi == some (.ptr 0 488) &&
    w1500.S4.reg .rsp == some (.ptr 0 24) && w1500.S4.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1500.S4.mem 0 24 8 == .retAddr && writesWithin w1500.S4 [(0, 24, 32)] &&
    w1500.S4.regions == [5456, 40, 64] &&
    keeps w1500.S5 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1500.S5.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1500.S5.reg .rdi == some (.load 0 424 8) &&
    w1500.S5.reg .rsp == some (.ptr 0 24) && w1500.S5.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1500.S5.mem 0 24 8 == .retAddr && writesWithin w1500.S5 [(0, 24, 32)] &&
    w1500.S5.regions == [5456, 40, 64] &&
    keeps w1500.S6 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1500.S6.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1500.S6.reg .rdi == some (.load 0 392 8) &&
    w1500.S6.reg .rsp == some (.ptr 0 24) && w1500.S6.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1500.S6.mem 0 24 8 == .retAddr && writesWithin w1500.S6 [(0, 24, 32)] &&
    w1500.S6.regions == [5456, 40, 64] && csOk w1500.S7 &&
    keeps w1500.S7 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1500.S7.reg .rdi == some (.load 1 32 8) &&
    w1500.S7.reg .rsp == some (.ptr 0 24) && loadSym w1500.S7.mem 0 24 8 == .retAddr &&
    writesWithin w1500.S7 [(0, 24, 32)] && w1500.S7.regions == [5456, 40, 64] && csOk w1500.S8 &&
    keeps w1500.S8 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1500.S8.reg .rdi == some (.load 1 8 8) &&
    w1500.S8.reg .rsp == some (.ptr 0 24) && loadSym w1500.S8.mem 0 24 8 == .retAddr &&
    writesWithin w1500.S8 [(0, 24, 32)] && w1500.S8.regions == [5456, 40, 64]) = true := by
  decide +kernel

end

end X86.Pilot.StackOpenWalksW8
