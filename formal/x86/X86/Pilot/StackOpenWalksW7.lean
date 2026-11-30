module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym

/-!
# `stack_open::open`: the walks from directives 1416 to 1449

From `scripts/walkgen.py Stack_open_open` (its draft's walks starting in this range, the cuts of the whole function).
Region 0 is the stack, 5456 bytes up to the return address's end (the body's RSP, `B m`, at 32), each walk's decided
check (`wI_ok`) its leaves' registers, writes and regions.
-/

namespace X86.Pilot.StackOpenWalksW7

open X86.Sym X86.Code.F.Stack_open_open

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w1416` from directive 1416, `andq $-64, %r12`; regions 1 at `.load 0 304 8`. -/
def S1416 : SState := ((init [5456, 64] [(.r15, .ptr 0 224), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 304
    8) 1 0
/-- Walk `w1425` from directive 1425, `.LStack_open_open_149:`; regions 1 at `.reg .r14` -56, 2 at `.load 0 304
8`. -/
def S1425 : SState := (((init [5456, 64, 64] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r14) 1 56).withAlias
    (.load 0 304 8) 2 0
/-- Walk `w1430` from directive 1430, `.LStack_open_open_151:`; regions 1 at `.reg .r14` -32, 2 at `.load 0 304
8`. -/
def S1430 : SState := (((init [5456, 40, 64] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r14) 1 32).withAlias
    (.load 0 304 8) 2 0
/-- Walk `w1435` from directive 1435, `.LStack_open_open_153:`; regions 1 at `.reg .r14` -8, 2 at `.load 0 304 8`. -/
def S1435 : SState := (((init [5456, 16, 64] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r14) 1 8).withAlias
    (.load 0 304 8) 2 0
/-- Walk `w1440` from directive 1440, `.LStack_open_open_155:`; regions 1 at `.load 0 304 8`. -/
def S1440 : SState := ((init [5456, 64] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 304 8) 1 0
/-- Walk `w1449` from directive 1449, `.LStack_open_open_158:`; regions 1 at `.load 0 304 8`. -/
def S1449 : SState := ((init [5456, 64] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 304 8) 1 0

sym_walk w1416 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1416 S1416
sym_walk w1425 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1425 S1425
sym_walk w1430 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1430 S1430
sym_walk w1435 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1435 S1435
sym_walk w1440 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1440 S1440
sym_walk w1449 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1449 S1449

theorem w1416_ok : (keeps w1416.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1416.S0.reg .rax == some (.bin .add .W64 (.load 0 136 8) (.lit 256)) && w1416.S0.reg .rbx == some (.lit 0) &&
    w1416.S0.reg .rbp == some (.ptr 0 376) && w1416.S0.reg .rsp == some (.ptr 0 32) &&
w1416.S0.reg .r12 == some (.ite (.cmp .ult .W64 (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552)))
      (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552))) &&
    w1416.S0.reg .r15 == some (.load 0 136 8) &&
    loadSym w1416.S0.mem 0 208 8 == .bin .add .W64 (.load 0 136 8) (.lit 256) &&
    loadSym w1416.S0.mem 0 176 8 == .bin .sub .W64 (.load 0 320 8) (.lit 1) &&
    loadSym w1416.S0.mem 0 680 8 == .load 1 24 8 && loadSym w1416.S0.mem 0 672 8 == .load 1 16 8 &&
    loadSym w1416.S0.mem 0 664 8 == .load 1 8 8 && loadSym w1416.S0.mem 0 656 8 == .load 1 0 8 &&
    loadSym w1416.S0.mem 0 712 8 == .load 1 56 8 && loadSym w1416.S0.mem 0 704 8 == .load 1 48 8 &&
    loadSym w1416.S0.mem 0 696 8 == .load 1 40 8 && loadSym w1416.S0.mem 0 688 8 == .load 1 32 8 &&
    loadSym w1416.S0.mem 0 80 8 == .bin .shl .W64 (.load 0 80 8) (.lit 6) &&
    writesWithin w1416.S0 [(0, 80, 88), (0, 176, 184), (0, 208, 216), (0, 656, 720)] &&
    w1416.S0.regions == [5456, 64] &&
    keeps w1416.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1416.S1.reg .rbx == some (.load 0 400 8) && w1416.S1.reg .rdi == some (.load 0 472 8) &&
    w1416.S1.reg .rsp == some (.ptr 0 24) &&
w1416.S1.reg .r12 == some (.ite (.cmp .ult .W64 (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552)))
      (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552))) &&
    w1416.S1.reg .r15 == some (.load 0 136 8) && loadSym w1416.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1416.S1 [(0, 24, 32)] && w1416.S1.regions == [5456, 64] &&
    keeps w1416.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1416.S2.reg .rbx == some (.load 0 400 8) && w1416.S2.reg .rdi == some (.load 0 448 8) &&
    w1416.S2.reg .rsp == some (.ptr 0 24) &&
w1416.S2.reg .r12 == some (.ite (.cmp .ult .W64 (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552)))
      (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552))) &&
    w1416.S2.reg .r15 == some (.load 0 136 8) && loadSym w1416.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1416.S2 [(0, 24, 32)] && w1416.S2.regions == [5456, 64] &&
    keeps w1416.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1416.S3.reg .rbx == some (.load 0 400 8) && w1416.S3.reg .rdi == some (.ptr 0 488) &&
    w1416.S3.reg .rsp == some (.ptr 0 24) &&
w1416.S3.reg .r12 == some (.ite (.cmp .ult .W64 (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552)))
      (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552))) &&
    w1416.S3.reg .r15 == some (.load 0 136 8) && loadSym w1416.S3.mem 0 24 8 == .retAddr &&
    writesWithin w1416.S3 [(0, 24, 32)] && w1416.S3.regions == [5456, 64] &&
    keeps w1416.S4 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1416.S4.reg .rbx == some (.load 0 400 8) && w1416.S4.reg .rdi == some (.load 0 424 8) &&
    w1416.S4.reg .rsp == some (.ptr 0 24) &&
w1416.S4.reg .r12 == some (.ite (.cmp .ult .W64 (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552)))
      (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552))) &&
    w1416.S4.reg .r15 == some (.load 0 136 8) && loadSym w1416.S4.mem 0 24 8 == .retAddr &&
    writesWithin w1416.S4 [(0, 24, 32)] && w1416.S4.regions == [5456, 64] &&
    keeps w1416.S5 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1416.S5.reg .rbx == some (.load 0 400 8) && w1416.S5.reg .rdi == some (.load 0 392 8) &&
    w1416.S5.reg .rsp == some (.ptr 0 24) &&
w1416.S5.reg .r12 == some (.ite (.cmp .ult .W64 (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552)))
      (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552))) &&
    w1416.S5.reg .r15 == some (.load 0 136 8) && loadSym w1416.S5.mem 0 24 8 == .retAddr &&
    writesWithin w1416.S5 [(0, 24, 32)] && w1416.S5.regions == [5456, 64] &&
    keeps w1416.S6 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w1416.S6.reg .rbx == some (.load 0 400 8) && w1416.S6.reg .rsp == some (.ptr 0 32) &&
w1416.S6.reg .r12 == some (.ite (.cmp .ult .W64 (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552)))
      (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552))) &&
    w1416.S6.reg .r14 == some (.bin .add .W64 (.lit 56) (.load 0 392 8)) &&
    w1416.S6.reg .r15 == some (.load 0 136 8) && w1416.S6.mem == [] && w1416.S6.regions == [5456, 64] &&
    keeps w1416.S7 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1416.S7.reg .rbx == some (.load 0 376 8) && w1416.S7.reg .rdi == some (.load 0 368 8) &&
    w1416.S7.reg .rsp == some (.ptr 0 24) &&
w1416.S7.reg .r12 == some (.ite (.cmp .ult .W64 (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552)))
      (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552))) &&
    w1416.S7.reg .r15 == some (.load 0 136 8) && loadSym w1416.S7.mem 0 24 8 == .retAddr &&
    writesWithin w1416.S7 [(0, 24, 32)] && w1416.S7.regions == [5456, 64] &&
    keeps w1416.S8 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w1416.S8.reg .rbx == some (.load 0 376 8) && w1416.S8.reg .rsp == some (.ptr 0 32) &&
w1416.S8.reg .r12 == some (.ite (.cmp .ult .W64 (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552)))
      (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552))) &&
    w1416.S8.reg .r14 == some (.bin .add .W64 (.lit 8) (.load 0 368 8)) &&
    w1416.S8.reg .r15 == some (.load 0 136 8) && w1416.S8.mem == [] && w1416.S8.regions == [5456, 64] &&
    keeps w1416.S9 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1416.S9.reg .rbx == some (.load 0 352 8) && w1416.S9.reg .rdi == some (.load 0 344 8) &&
    w1416.S9.reg .rsp == some (.ptr 0 24) &&
w1416.S9.reg .r12 == some (.ite (.cmp .ult .W64 (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552)))
      (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552))) &&
    w1416.S9.reg .r15 == some (.load 0 136 8) && loadSym w1416.S9.mem 0 24 8 == .retAddr &&
    writesWithin w1416.S9 [(0, 24, 32)] && w1416.S9.regions == [5456, 64] &&
    keeps w1416.S10 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w1416.S10.reg .rbx == some (.load 0 352 8) && w1416.S10.reg .rsp == some (.ptr 0 32) &&
w1416.S10.reg .r12 == some (.ite (.cmp .ult .W64 (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552)))
      (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552))) &&
    w1416.S10.reg .r14 == some (.bin .add .W64 (.lit 8) (.load 0 344 8)) &&
    w1416.S10.reg .r15 == some (.load 0 136 8) && w1416.S10.mem == [] && w1416.S10.regions == [5456, 64] &&
    keeps w1416.S11 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1416.S11.reg .rbx == some (.load 0 240 8) && w1416.S11.reg .rdi == some (.load 0 232 8) &&
    w1416.S11.reg .rsp == some (.ptr 0 24) &&
w1416.S11.reg .r12 == some (.ite (.cmp .ult .W64 (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552)))
      (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552))) &&
    w1416.S11.reg .r15 == some (.load 0 136 8) && loadSym w1416.S11.mem 0 24 8 == .retAddr &&
    writesWithin w1416.S11 [(0, 24, 32)] && w1416.S11.regions == [5456, 64] &&
    keeps w1416.S12 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w1416.S12.reg .rbx == some (.load 0 240 8) && w1416.S12.reg .rsp == some (.ptr 0 32) &&
w1416.S12.reg .r12 == some (.ite (.cmp .ult .W64 (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552)))
      (.reg .r14) (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552))) &&
    w1416.S12.reg .r14 == some (.bin .add .W64 (.lit 56) (.load 0 232 8)) &&
    w1416.S12.reg .r15 == some (.load 0 136 8) && w1416.S12.mem == [] &&
    w1416.S12.regions == [5456, 64]) = true := by
  decide +kernel

theorem w1425_ok : (keeps w1425.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1425.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1425.S0.reg .rsp == some (.ptr 0 32) &&
    w1425.S0.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) && w1425.S0.mem == [] &&
    w1425.S0.regions == [5456, 64, 64] &&
    keeps w1425.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1425.S1.reg .rax == some (.bin .add .W64 (.reg .r15) (.lit 256)) && w1425.S1.reg .rbx == some (.lit 0) &&
    w1425.S1.reg .rbp == some (.ptr 0 376) && w1425.S1.reg .rsp == some (.ptr 0 32) &&
    w1425.S1.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1425.S1.mem 0 208 8 == .bin .add .W64 (.reg .r15) (.lit 256) &&
    loadSym w1425.S1.mem 0 176 8 == .bin .sub .W64 (.load 0 320 8) (.lit 1) &&
    loadSym w1425.S1.mem 0 680 8 == .load 2 24 8 && loadSym w1425.S1.mem 0 672 8 == .load 2 16 8 &&
    loadSym w1425.S1.mem 0 664 8 == .load 2 8 8 && loadSym w1425.S1.mem 0 656 8 == .load 2 0 8 &&
    loadSym w1425.S1.mem 0 712 8 == .load 2 56 8 && loadSym w1425.S1.mem 0 704 8 == .load 2 48 8 &&
    loadSym w1425.S1.mem 0 696 8 == .load 2 40 8 && loadSym w1425.S1.mem 0 688 8 == .load 2 32 8 &&
    loadSym w1425.S1.mem 0 80 8 == .bin .shl .W64 (.load 0 80 8) (.lit 6) &&
    writesWithin w1425.S1 [(0, 80, 88), (0, 176, 184), (0, 208, 216), (0, 656, 720)] &&
    w1425.S1.regions == [5456, 64, 64] &&
    keeps w1425.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1425.S2.reg .rbx == some (.load 0 400 8) && w1425.S2.reg .rdi == some (.load 0 472 8) &&
    w1425.S2.reg .rsp == some (.ptr 0 24) && w1425.S2.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1425.S2.mem 0 24 8 == .retAddr && writesWithin w1425.S2 [(0, 24, 32)] &&
    w1425.S2.regions == [5456, 64, 64] &&
    keeps w1425.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1425.S3.reg .rbx == some (.load 0 400 8) && w1425.S3.reg .rdi == some (.load 0 448 8) &&
    w1425.S3.reg .rsp == some (.ptr 0 24) && w1425.S3.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1425.S3.mem 0 24 8 == .retAddr && writesWithin w1425.S3 [(0, 24, 32)] &&
    w1425.S3.regions == [5456, 64, 64] &&
    keeps w1425.S4 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1425.S4.reg .rbx == some (.load 0 400 8) && w1425.S4.reg .rdi == some (.ptr 0 488) &&
    w1425.S4.reg .rsp == some (.ptr 0 24) && w1425.S4.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1425.S4.mem 0 24 8 == .retAddr && writesWithin w1425.S4 [(0, 24, 32)] &&
    w1425.S4.regions == [5456, 64, 64] &&
    keeps w1425.S5 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1425.S5.reg .rbx == some (.load 0 400 8) && w1425.S5.reg .rdi == some (.load 0 424 8) &&
    w1425.S5.reg .rsp == some (.ptr 0 24) && w1425.S5.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1425.S5.mem 0 24 8 == .retAddr && writesWithin w1425.S5 [(0, 24, 32)] &&
    w1425.S5.regions == [5456, 64, 64] &&
    keeps w1425.S6 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1425.S6.reg .rbx == some (.load 0 400 8) && w1425.S6.reg .rdi == some (.load 0 392 8) &&
    w1425.S6.reg .rsp == some (.ptr 0 24) && w1425.S6.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1425.S6.mem 0 24 8 == .retAddr && writesWithin w1425.S6 [(0, 24, 32)] &&
    w1425.S6.regions == [5456, 64, 64] &&
    keeps w1425.S7 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1425.S7.reg .rbx == some (.load 0 400 8) && w1425.S7.reg .rsp == some (.ptr 0 32) &&
    w1425.S7.reg .r14 == some (.bin .add .W64 (.lit 56) (.load 0 392 8)) && w1425.S7.mem == [] &&
    w1425.S7.regions == [5456, 64, 64] &&
    keeps w1425.S8 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1425.S8.reg .rbx == some (.load 0 376 8) && w1425.S8.reg .rdi == some (.load 0 368 8) &&
    w1425.S8.reg .rsp == some (.ptr 0 24) && w1425.S8.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1425.S8.mem 0 24 8 == .retAddr && writesWithin w1425.S8 [(0, 24, 32)] &&
    w1425.S8.regions == [5456, 64, 64] &&
    keeps w1425.S9 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1425.S9.reg .rbx == some (.load 0 376 8) && w1425.S9.reg .rsp == some (.ptr 0 32) &&
    w1425.S9.reg .r14 == some (.bin .add .W64 (.lit 8) (.load 0 368 8)) && w1425.S9.mem == [] &&
    w1425.S9.regions == [5456, 64, 64] &&
    keeps w1425.S10 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1425.S10.reg .rbx == some (.load 0 352 8) && w1425.S10.reg .rdi == some (.load 0 344 8) &&
    w1425.S10.reg .rsp == some (.ptr 0 24) && w1425.S10.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1425.S10.mem 0 24 8 == .retAddr && writesWithin w1425.S10 [(0, 24, 32)] &&
    w1425.S10.regions == [5456, 64, 64] &&
    keeps w1425.S11 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1425.S11.reg .rbx == some (.load 0 352 8) && w1425.S11.reg .rsp == some (.ptr 0 32) &&
    w1425.S11.reg .r14 == some (.bin .add .W64 (.lit 8) (.load 0 344 8)) && w1425.S11.mem == [] &&
    w1425.S11.regions == [5456, 64, 64] &&
    keeps w1425.S12 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1425.S12.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1425.S12.reg .rdi == some (.load 0 232 8) &&
    w1425.S12.reg .rsp == some (.ptr 0 24) && w1425.S12.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1425.S12.mem 0 24 8 == .retAddr && writesWithin w1425.S12 [(0, 24, 32)] &&
    w1425.S12.regions == [5456, 64, 64] && csOk w1425.S13 &&
    keeps w1425.S13 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1425.S13.reg .rdi == some (.load 1 56 8) &&
    w1425.S13.reg .rsp == some (.ptr 0 24) && loadSym w1425.S13.mem 0 24 8 == .retAddr &&
    writesWithin w1425.S13 [(0, 24, 32)] && w1425.S13.regions == [5456, 64, 64] && csOk w1425.S14 &&
    keeps w1425.S14 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1425.S14.reg .rdi == some (.load 1 32 8) &&
    w1425.S14.reg .rsp == some (.ptr 0 24) && loadSym w1425.S14.mem 0 24 8 == .retAddr &&
    writesWithin w1425.S14 [(0, 24, 32)] && w1425.S14.regions == [5456, 64, 64] && csOk w1425.S15 &&
    keeps w1425.S15 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1425.S15.reg .rdi == some (.load 1 8 8) &&
    w1425.S15.reg .rsp == some (.ptr 0 24) && loadSym w1425.S15.mem 0 24 8 == .retAddr &&
    writesWithin w1425.S15 [(0, 24, 32)] && w1425.S15.regions == [5456, 64, 64]) = true := by
  decide +kernel

theorem w1430_ok : (keeps w1430.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1430.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1430.S0.reg .rsp == some (.ptr 0 32) &&
    w1430.S0.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) && w1430.S0.mem == [] &&
    w1430.S0.regions == [5456, 40, 64] &&
    keeps w1430.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1430.S1.reg .rax == some (.bin .add .W64 (.reg .r15) (.lit 256)) && w1430.S1.reg .rbx == some (.lit 0) &&
    w1430.S1.reg .rbp == some (.ptr 0 376) && w1430.S1.reg .rsp == some (.ptr 0 32) &&
    w1430.S1.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1430.S1.mem 0 208 8 == .bin .add .W64 (.reg .r15) (.lit 256) &&
    loadSym w1430.S1.mem 0 176 8 == .bin .sub .W64 (.load 0 320 8) (.lit 1) &&
    loadSym w1430.S1.mem 0 680 8 == .load 2 24 8 && loadSym w1430.S1.mem 0 672 8 == .load 2 16 8 &&
    loadSym w1430.S1.mem 0 664 8 == .load 2 8 8 && loadSym w1430.S1.mem 0 656 8 == .load 2 0 8 &&
    loadSym w1430.S1.mem 0 712 8 == .load 2 56 8 && loadSym w1430.S1.mem 0 704 8 == .load 2 48 8 &&
    loadSym w1430.S1.mem 0 696 8 == .load 2 40 8 && loadSym w1430.S1.mem 0 688 8 == .load 2 32 8 &&
    loadSym w1430.S1.mem 0 80 8 == .bin .shl .W64 (.load 0 80 8) (.lit 6) &&
    writesWithin w1430.S1 [(0, 80, 88), (0, 176, 184), (0, 208, 216), (0, 656, 720)] &&
    w1430.S1.regions == [5456, 40, 64] &&
    keeps w1430.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1430.S2.reg .rbx == some (.load 0 400 8) && w1430.S2.reg .rdi == some (.load 0 472 8) &&
    w1430.S2.reg .rsp == some (.ptr 0 24) && w1430.S2.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1430.S2.mem 0 24 8 == .retAddr && writesWithin w1430.S2 [(0, 24, 32)] &&
    w1430.S2.regions == [5456, 40, 64] &&
    keeps w1430.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1430.S3.reg .rbx == some (.load 0 400 8) && w1430.S3.reg .rdi == some (.load 0 448 8) &&
    w1430.S3.reg .rsp == some (.ptr 0 24) && w1430.S3.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1430.S3.mem 0 24 8 == .retAddr && writesWithin w1430.S3 [(0, 24, 32)] &&
    w1430.S3.regions == [5456, 40, 64] &&
    keeps w1430.S4 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1430.S4.reg .rbx == some (.load 0 400 8) && w1430.S4.reg .rdi == some (.ptr 0 488) &&
    w1430.S4.reg .rsp == some (.ptr 0 24) && w1430.S4.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1430.S4.mem 0 24 8 == .retAddr && writesWithin w1430.S4 [(0, 24, 32)] &&
    w1430.S4.regions == [5456, 40, 64] &&
    keeps w1430.S5 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1430.S5.reg .rbx == some (.load 0 400 8) && w1430.S5.reg .rdi == some (.load 0 424 8) &&
    w1430.S5.reg .rsp == some (.ptr 0 24) && w1430.S5.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1430.S5.mem 0 24 8 == .retAddr && writesWithin w1430.S5 [(0, 24, 32)] &&
    w1430.S5.regions == [5456, 40, 64] &&
    keeps w1430.S6 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1430.S6.reg .rbx == some (.load 0 400 8) && w1430.S6.reg .rdi == some (.load 0 392 8) &&
    w1430.S6.reg .rsp == some (.ptr 0 24) && w1430.S6.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1430.S6.mem 0 24 8 == .retAddr && writesWithin w1430.S6 [(0, 24, 32)] &&
    w1430.S6.regions == [5456, 40, 64] &&
    keeps w1430.S7 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1430.S7.reg .rbx == some (.load 0 400 8) && w1430.S7.reg .rsp == some (.ptr 0 32) &&
    w1430.S7.reg .r14 == some (.bin .add .W64 (.lit 56) (.load 0 392 8)) && w1430.S7.mem == [] &&
    w1430.S7.regions == [5456, 40, 64] &&
    keeps w1430.S8 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1430.S8.reg .rbx == some (.load 0 376 8) && w1430.S8.reg .rdi == some (.load 0 368 8) &&
    w1430.S8.reg .rsp == some (.ptr 0 24) && w1430.S8.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1430.S8.mem 0 24 8 == .retAddr && writesWithin w1430.S8 [(0, 24, 32)] &&
    w1430.S8.regions == [5456, 40, 64] &&
    keeps w1430.S9 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1430.S9.reg .rbx == some (.load 0 376 8) && w1430.S9.reg .rsp == some (.ptr 0 32) &&
    w1430.S9.reg .r14 == some (.bin .add .W64 (.lit 8) (.load 0 368 8)) && w1430.S9.mem == [] &&
    w1430.S9.regions == [5456, 40, 64] &&
    keeps w1430.S10 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1430.S10.reg .rbx == some (.load 0 352 8) && w1430.S10.reg .rdi == some (.load 0 344 8) &&
    w1430.S10.reg .rsp == some (.ptr 0 24) && w1430.S10.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1430.S10.mem 0 24 8 == .retAddr && writesWithin w1430.S10 [(0, 24, 32)] &&
    w1430.S10.regions == [5456, 40, 64] &&
    keeps w1430.S11 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1430.S11.reg .rbx == some (.load 0 352 8) && w1430.S11.reg .rsp == some (.ptr 0 32) &&
    w1430.S11.reg .r14 == some (.bin .add .W64 (.lit 8) (.load 0 344 8)) && w1430.S11.mem == [] &&
    w1430.S11.regions == [5456, 40, 64] &&
    keeps w1430.S12 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1430.S12.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1430.S12.reg .rdi == some (.load 0 232 8) &&
    w1430.S12.reg .rsp == some (.ptr 0 24) && w1430.S12.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1430.S12.mem 0 24 8 == .retAddr && writesWithin w1430.S12 [(0, 24, 32)] &&
    w1430.S12.regions == [5456, 40, 64] && csOk w1430.S13 &&
    keeps w1430.S13 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1430.S13.reg .rdi == some (.load 1 32 8) &&
    w1430.S13.reg .rsp == some (.ptr 0 24) && loadSym w1430.S13.mem 0 24 8 == .retAddr &&
    writesWithin w1430.S13 [(0, 24, 32)] && w1430.S13.regions == [5456, 40, 64] && csOk w1430.S14 &&
    keeps w1430.S14 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1430.S14.reg .rdi == some (.load 1 8 8) &&
    w1430.S14.reg .rsp == some (.ptr 0 24) && loadSym w1430.S14.mem 0 24 8 == .retAddr &&
    writesWithin w1430.S14 [(0, 24, 32)] && w1430.S14.regions == [5456, 40, 64]) = true := by
  decide +kernel

theorem w1435_ok : (keeps w1435.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1435.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1435.S0.reg .rsp == some (.ptr 0 32) &&
    w1435.S0.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) && w1435.S0.mem == [] &&
    w1435.S0.regions == [5456, 16, 64] &&
    keeps w1435.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1435.S1.reg .rax == some (.bin .add .W64 (.reg .r15) (.lit 256)) && w1435.S1.reg .rbx == some (.lit 0) &&
    w1435.S1.reg .rbp == some (.ptr 0 376) && w1435.S1.reg .rsp == some (.ptr 0 32) &&
    w1435.S1.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1435.S1.mem 0 208 8 == .bin .add .W64 (.reg .r15) (.lit 256) &&
    loadSym w1435.S1.mem 0 176 8 == .bin .sub .W64 (.load 0 320 8) (.lit 1) &&
    loadSym w1435.S1.mem 0 680 8 == .load 2 24 8 && loadSym w1435.S1.mem 0 672 8 == .load 2 16 8 &&
    loadSym w1435.S1.mem 0 664 8 == .load 2 8 8 && loadSym w1435.S1.mem 0 656 8 == .load 2 0 8 &&
    loadSym w1435.S1.mem 0 712 8 == .load 2 56 8 && loadSym w1435.S1.mem 0 704 8 == .load 2 48 8 &&
    loadSym w1435.S1.mem 0 696 8 == .load 2 40 8 && loadSym w1435.S1.mem 0 688 8 == .load 2 32 8 &&
    loadSym w1435.S1.mem 0 80 8 == .bin .shl .W64 (.load 0 80 8) (.lit 6) &&
    writesWithin w1435.S1 [(0, 80, 88), (0, 176, 184), (0, 208, 216), (0, 656, 720)] &&
    w1435.S1.regions == [5456, 16, 64] &&
    keeps w1435.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1435.S2.reg .rbx == some (.load 0 400 8) && w1435.S2.reg .rdi == some (.load 0 472 8) &&
    w1435.S2.reg .rsp == some (.ptr 0 24) && w1435.S2.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1435.S2.mem 0 24 8 == .retAddr && writesWithin w1435.S2 [(0, 24, 32)] &&
    w1435.S2.regions == [5456, 16, 64] &&
    keeps w1435.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1435.S3.reg .rbx == some (.load 0 400 8) && w1435.S3.reg .rdi == some (.load 0 448 8) &&
    w1435.S3.reg .rsp == some (.ptr 0 24) && w1435.S3.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1435.S3.mem 0 24 8 == .retAddr && writesWithin w1435.S3 [(0, 24, 32)] &&
    w1435.S3.regions == [5456, 16, 64] &&
    keeps w1435.S4 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1435.S4.reg .rbx == some (.load 0 400 8) && w1435.S4.reg .rdi == some (.ptr 0 488) &&
    w1435.S4.reg .rsp == some (.ptr 0 24) && w1435.S4.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1435.S4.mem 0 24 8 == .retAddr && writesWithin w1435.S4 [(0, 24, 32)] &&
    w1435.S4.regions == [5456, 16, 64] &&
    keeps w1435.S5 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1435.S5.reg .rbx == some (.load 0 400 8) && w1435.S5.reg .rdi == some (.load 0 424 8) &&
    w1435.S5.reg .rsp == some (.ptr 0 24) && w1435.S5.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1435.S5.mem 0 24 8 == .retAddr && writesWithin w1435.S5 [(0, 24, 32)] &&
    w1435.S5.regions == [5456, 16, 64] &&
    keeps w1435.S6 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1435.S6.reg .rbx == some (.load 0 400 8) && w1435.S6.reg .rdi == some (.load 0 392 8) &&
    w1435.S6.reg .rsp == some (.ptr 0 24) && w1435.S6.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1435.S6.mem 0 24 8 == .retAddr && writesWithin w1435.S6 [(0, 24, 32)] &&
    w1435.S6.regions == [5456, 16, 64] &&
    keeps w1435.S7 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1435.S7.reg .rbx == some (.load 0 400 8) && w1435.S7.reg .rsp == some (.ptr 0 32) &&
    w1435.S7.reg .r14 == some (.bin .add .W64 (.lit 56) (.load 0 392 8)) && w1435.S7.mem == [] &&
    w1435.S7.regions == [5456, 16, 64] &&
    keeps w1435.S8 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1435.S8.reg .rbx == some (.load 0 376 8) && w1435.S8.reg .rdi == some (.load 0 368 8) &&
    w1435.S8.reg .rsp == some (.ptr 0 24) && w1435.S8.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1435.S8.mem 0 24 8 == .retAddr && writesWithin w1435.S8 [(0, 24, 32)] &&
    w1435.S8.regions == [5456, 16, 64] &&
    keeps w1435.S9 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1435.S9.reg .rbx == some (.load 0 376 8) && w1435.S9.reg .rsp == some (.ptr 0 32) &&
    w1435.S9.reg .r14 == some (.bin .add .W64 (.lit 8) (.load 0 368 8)) && w1435.S9.mem == [] &&
    w1435.S9.regions == [5456, 16, 64] &&
    keeps w1435.S10 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1435.S10.reg .rbx == some (.load 0 352 8) && w1435.S10.reg .rdi == some (.load 0 344 8) &&
    w1435.S10.reg .rsp == some (.ptr 0 24) && w1435.S10.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1435.S10.mem 0 24 8 == .retAddr && writesWithin w1435.S10 [(0, 24, 32)] &&
    w1435.S10.regions == [5456, 16, 64] &&
    keeps w1435.S11 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1435.S11.reg .rbx == some (.load 0 352 8) && w1435.S11.reg .rsp == some (.ptr 0 32) &&
    w1435.S11.reg .r14 == some (.bin .add .W64 (.lit 8) (.load 0 344 8)) && w1435.S11.mem == [] &&
    w1435.S11.regions == [5456, 16, 64] &&
    keeps w1435.S12 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1435.S12.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1435.S12.reg .rdi == some (.load 0 232 8) &&
    w1435.S12.reg .rsp == some (.ptr 0 24) && w1435.S12.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1435.S12.mem 0 24 8 == .retAddr && writesWithin w1435.S12 [(0, 24, 32)] &&
    w1435.S12.regions == [5456, 16, 64] && csOk w1435.S13 &&
    keeps w1435.S13 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1435.S13.reg .rdi == some (.load 1 8 8) &&
    w1435.S13.reg .rsp == some (.ptr 0 24) && loadSym w1435.S13.mem 0 24 8 == .retAddr &&
    writesWithin w1435.S13 [(0, 24, 32)] && w1435.S13.regions == [5456, 16, 64]) = true := by
  decide +kernel

theorem w1440_ok : (keeps w1440.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1440.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1440.S0.reg .rsp == some (.ptr 0 32) &&
    w1440.S0.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) && w1440.S0.mem == [] &&
    w1440.S0.regions == [5456, 64] &&
    keeps w1440.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1440.S1.reg .rax == some (.bin .add .W64 (.reg .r15) (.lit 256)) && w1440.S1.reg .rbx == some (.lit 0) &&
    w1440.S1.reg .rbp == some (.ptr 0 376) && w1440.S1.reg .rsp == some (.ptr 0 32) &&
    w1440.S1.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1440.S1.mem 0 208 8 == .bin .add .W64 (.reg .r15) (.lit 256) &&
    loadSym w1440.S1.mem 0 176 8 == .bin .sub .W64 (.load 0 320 8) (.lit 1) &&
    loadSym w1440.S1.mem 0 680 8 == .load 1 24 8 && loadSym w1440.S1.mem 0 672 8 == .load 1 16 8 &&
    loadSym w1440.S1.mem 0 664 8 == .load 1 8 8 && loadSym w1440.S1.mem 0 656 8 == .load 1 0 8 &&
    loadSym w1440.S1.mem 0 712 8 == .load 1 56 8 && loadSym w1440.S1.mem 0 704 8 == .load 1 48 8 &&
    loadSym w1440.S1.mem 0 696 8 == .load 1 40 8 && loadSym w1440.S1.mem 0 688 8 == .load 1 32 8 &&
    loadSym w1440.S1.mem 0 80 8 == .bin .shl .W64 (.load 0 80 8) (.lit 6) &&
    writesWithin w1440.S1 [(0, 80, 88), (0, 176, 184), (0, 208, 216), (0, 656, 720)] &&
    w1440.S1.regions == [5456, 64] &&
    keeps w1440.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1440.S2.reg .rbx == some (.load 0 400 8) && w1440.S2.reg .rdi == some (.load 0 472 8) &&
    w1440.S2.reg .rsp == some (.ptr 0 24) && w1440.S2.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1440.S2.mem 0 24 8 == .retAddr && writesWithin w1440.S2 [(0, 24, 32)] &&
    w1440.S2.regions == [5456, 64] &&
    keeps w1440.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1440.S3.reg .rbx == some (.load 0 400 8) && w1440.S3.reg .rdi == some (.load 0 448 8) &&
    w1440.S3.reg .rsp == some (.ptr 0 24) && w1440.S3.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1440.S3.mem 0 24 8 == .retAddr && writesWithin w1440.S3 [(0, 24, 32)] &&
    w1440.S3.regions == [5456, 64] &&
    keeps w1440.S4 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1440.S4.reg .rbx == some (.load 0 400 8) && w1440.S4.reg .rdi == some (.ptr 0 488) &&
    w1440.S4.reg .rsp == some (.ptr 0 24) && w1440.S4.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1440.S4.mem 0 24 8 == .retAddr && writesWithin w1440.S4 [(0, 24, 32)] &&
    w1440.S4.regions == [5456, 64] &&
    keeps w1440.S5 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1440.S5.reg .rbx == some (.load 0 400 8) && w1440.S5.reg .rdi == some (.load 0 424 8) &&
    w1440.S5.reg .rsp == some (.ptr 0 24) && w1440.S5.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1440.S5.mem 0 24 8 == .retAddr && writesWithin w1440.S5 [(0, 24, 32)] &&
    w1440.S5.regions == [5456, 64] &&
    keeps w1440.S6 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1440.S6.reg .rbx == some (.load 0 400 8) && w1440.S6.reg .rdi == some (.load 0 392 8) &&
    w1440.S6.reg .rsp == some (.ptr 0 24) && w1440.S6.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1440.S6.mem 0 24 8 == .retAddr && writesWithin w1440.S6 [(0, 24, 32)] &&
    w1440.S6.regions == [5456, 64] &&
    keeps w1440.S7 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1440.S7.reg .rbx == some (.load 0 400 8) && w1440.S7.reg .rsp == some (.ptr 0 32) &&
    w1440.S7.reg .r14 == some (.bin .add .W64 (.lit 56) (.load 0 392 8)) && w1440.S7.mem == [] &&
    w1440.S7.regions == [5456, 64] &&
    keeps w1440.S8 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1440.S8.reg .rbx == some (.load 0 376 8) && w1440.S8.reg .rdi == some (.load 0 368 8) &&
    w1440.S8.reg .rsp == some (.ptr 0 24) && w1440.S8.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1440.S8.mem 0 24 8 == .retAddr && writesWithin w1440.S8 [(0, 24, 32)] &&
    w1440.S8.regions == [5456, 64] &&
    keeps w1440.S9 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1440.S9.reg .rbx == some (.load 0 376 8) && w1440.S9.reg .rsp == some (.ptr 0 32) &&
    w1440.S9.reg .r14 == some (.bin .add .W64 (.lit 8) (.load 0 368 8)) && w1440.S9.mem == [] &&
    w1440.S9.regions == [5456, 64] &&
    keeps w1440.S10 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1440.S10.reg .rbx == some (.load 0 352 8) && w1440.S10.reg .rdi == some (.load 0 344 8) &&
    w1440.S10.reg .rsp == some (.ptr 0 24) && w1440.S10.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1440.S10.mem 0 24 8 == .retAddr && writesWithin w1440.S10 [(0, 24, 32)] &&
    w1440.S10.regions == [5456, 64] &&
    keeps w1440.S11 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1440.S11.reg .rbx == some (.load 0 352 8) && w1440.S11.reg .rsp == some (.ptr 0 32) &&
    w1440.S11.reg .r14 == some (.bin .add .W64 (.lit 8) (.load 0 344 8)) && w1440.S11.mem == [] &&
    w1440.S11.regions == [5456, 64] &&
    keeps w1440.S12 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1440.S12.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w1440.S12.reg .rdi == some (.load 0 232 8) &&
    w1440.S12.reg .rsp == some (.ptr 0 24) && w1440.S12.reg .r14 == some (.bin .add .W64 (.lit 88) (.reg .r14)) &&
    loadSym w1440.S12.mem 0 24 8 == .retAddr && writesWithin w1440.S12 [(0, 24, 32)] &&
    w1440.S12.regions == [5456, 64]) = true := by
  decide +kernel

theorem w1449_ok : (keeps w1449.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1449.S0.reg .rax == some (.bin .add .W64 (.reg .r15) (.lit 256)) && w1449.S0.reg .rbx == some (.lit 0) &&
    w1449.S0.reg .rbp == some (.ptr 0 376) && w1449.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w1449.S0.mem 0 208 8 == .bin .add .W64 (.reg .r15) (.lit 256) &&
    loadSym w1449.S0.mem 0 176 8 == .bin .sub .W64 (.load 0 320 8) (.lit 1) &&
    loadSym w1449.S0.mem 0 680 8 == .load 1 24 8 && loadSym w1449.S0.mem 0 672 8 == .load 1 16 8 &&
    loadSym w1449.S0.mem 0 664 8 == .load 1 8 8 && loadSym w1449.S0.mem 0 656 8 == .load 1 0 8 &&
    loadSym w1449.S0.mem 0 712 8 == .load 1 56 8 && loadSym w1449.S0.mem 0 704 8 == .load 1 48 8 &&
    loadSym w1449.S0.mem 0 696 8 == .load 1 40 8 && loadSym w1449.S0.mem 0 688 8 == .load 1 32 8 &&
    loadSym w1449.S0.mem 0 80 8 == .bin .shl .W64 (.load 0 80 8) (.lit 6) &&
    writesWithin w1449.S0 [(0, 80, 88), (0, 176, 184), (0, 208, 216), (0, 656, 720)] &&
    w1449.S0.regions == [5456, 64] &&
    keeps w1449.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1449.S1.reg .rbx == some (.load 0 400 8) && w1449.S1.reg .rdi == some (.load 0 472 8) &&
    w1449.S1.reg .rsp == some (.ptr 0 24) && loadSym w1449.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1449.S1 [(0, 24, 32)] && w1449.S1.regions == [5456, 64] &&
    keeps w1449.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1449.S2.reg .rbx == some (.load 0 400 8) && w1449.S2.reg .rdi == some (.load 0 448 8) &&
    w1449.S2.reg .rsp == some (.ptr 0 24) && loadSym w1449.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1449.S2 [(0, 24, 32)] && w1449.S2.regions == [5456, 64] &&
    keeps w1449.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1449.S3.reg .rbx == some (.load 0 400 8) && w1449.S3.reg .rdi == some (.ptr 0 488) &&
    w1449.S3.reg .rsp == some (.ptr 0 24) && loadSym w1449.S3.mem 0 24 8 == .retAddr &&
    writesWithin w1449.S3 [(0, 24, 32)] && w1449.S3.regions == [5456, 64] &&
    keeps w1449.S4 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1449.S4.reg .rbx == some (.load 0 400 8) && w1449.S4.reg .rdi == some (.load 0 424 8) &&
    w1449.S4.reg .rsp == some (.ptr 0 24) && loadSym w1449.S4.mem 0 24 8 == .retAddr &&
    writesWithin w1449.S4 [(0, 24, 32)] && w1449.S4.regions == [5456, 64] &&
    keeps w1449.S5 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1449.S5.reg .rbx == some (.load 0 400 8) && w1449.S5.reg .rdi == some (.load 0 392 8) &&
    w1449.S5.reg .rsp == some (.ptr 0 24) && loadSym w1449.S5.mem 0 24 8 == .retAddr &&
    writesWithin w1449.S5 [(0, 24, 32)] && w1449.S5.regions == [5456, 64] &&
    keeps w1449.S6 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1449.S6.reg .rbx == some (.load 0 400 8) && w1449.S6.reg .rsp == some (.ptr 0 32) &&
    w1449.S6.reg .r14 == some (.bin .add .W64 (.lit 56) (.load 0 392 8)) && w1449.S6.mem == [] &&
    w1449.S6.regions == [5456, 64] &&
    keeps w1449.S7 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1449.S7.reg .rbx == some (.load 0 376 8) && w1449.S7.reg .rdi == some (.load 0 368 8) &&
    w1449.S7.reg .rsp == some (.ptr 0 24) && loadSym w1449.S7.mem 0 24 8 == .retAddr &&
    writesWithin w1449.S7 [(0, 24, 32)] && w1449.S7.regions == [5456, 64] &&
    keeps w1449.S8 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1449.S8.reg .rbx == some (.load 0 376 8) && w1449.S8.reg .rsp == some (.ptr 0 32) &&
    w1449.S8.reg .r14 == some (.bin .add .W64 (.lit 8) (.load 0 368 8)) && w1449.S8.mem == [] &&
    w1449.S8.regions == [5456, 64] &&
    keeps w1449.S9 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1449.S9.reg .rbx == some (.load 0 352 8) && w1449.S9.reg .rdi == some (.load 0 344 8) &&
    w1449.S9.reg .rsp == some (.ptr 0 24) && loadSym w1449.S9.mem 0 24 8 == .retAddr &&
    writesWithin w1449.S9 [(0, 24, 32)] && w1449.S9.regions == [5456, 64] &&
    keeps w1449.S10 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1449.S10.reg .rbx == some (.load 0 352 8) && w1449.S10.reg .rsp == some (.ptr 0 32) &&
    w1449.S10.reg .r14 == some (.bin .add .W64 (.lit 8) (.load 0 344 8)) && w1449.S10.mem == [] &&
    w1449.S10.regions == [5456, 64]) = true := by
  decide +kernel

end

end X86.Pilot.StackOpenWalksW7
