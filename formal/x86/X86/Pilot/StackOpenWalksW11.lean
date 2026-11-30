module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym

/-!
# `stack_open::open`: the walks from directives 1880 to 1974

From `scripts/walkgen.py Stack_open_open` (its draft's walks starting in this range, the cuts of the whole function).
Region 0 is the stack, 5456 bytes up to the return address's end (the body's RSP, `B m`, at 32), each walk's decided
check (`wI_ok`) its leaves' registers, writes and regions.
-/

namespace X86.Pilot.StackOpenWalksW11

open X86.Sym X86.Code.F.Stack_open_open

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w1880` from directive 1880, `movq %r15, %rdi`. -/
def S1880 : SState := (init [5456] [(.r13, .ptr 0 336), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1883` from directive 1883, `movq %r13, %rdi`. -/
def S1883 : SState := (init [5456] [(.r13, .ptr 0 336), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1887` from directive 1887, `movq 312(%rsp), %rbx`. -/
def S1887 : SState := (init [5456] [(.r13, .ptr 0 336), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1892` from directive 1892, `cmpq $0, 304(%rsp)`. -/
def S1892 : SState := (init [5456] [(.r13, .ptr 0 336), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1896` from directive 1896, `.LStack_open_open_203:`. -/
def S1896 : SState := (init [5456] [(.r13, .ptr 0 336), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1904` from directive 1904, `movq %r15, %rdi`. -/
def S1904 : SState := (init [5456] [(.r13, .ptr 0 336), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1907` from directive 1907, `movq 1264(%rsp), %rax`. -/
def S1907 : SState := (init [5456] [(.r13, .ptr 0 336), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1924` from directive 1924, `cmpq 976(%rsp), %rbx`; regions 1 at `.bin .add .W64 (.load 0 1000 8) (.bin
.mul .W64 (.reg .rbx) (.lit 8))`, 2 at `.load 0 688 8`, 3 at `.load 0 136 8`, 4 at `.bin .add .W64 (.load 3
264 8) (.bin .mul .W64 (.bin .add .W64 (.load 3 272 8) (.bin .mul .W64 (.load 3 272 8) (.lit 2))) (.lit 8))`. -/
def S1924 : SState := (((((init [5456, 8, 24, 280, 24] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0
    4).withAlias (.bin .add .W64 (.load 0 1000 8) (.bin .mul .W64 (.reg .rbx) (.lit 8))) 1 0).withAlias (.load 0 688
    8) 2 0).withAlias (.load 0 136 8) 3 0).withAlias (.bin .add .W64 (.load 3 264 8) (.bin .mul .W64 (.bin .add .W64
    (.load 3 272 8) (.bin .mul .W64 (.load 3 272 8) (.lit 2))) (.lit 8))) 4 0
/-- Walk `w1940` from directive 1940, `movq %rax, %rdx`; regions 1 at `.load 0 688 8`, 2 at `.load 0 136 8`, 3 at
`.bin .add .W64 (.load 2 264 8) (.bin .mul .W64 (.bin .add .W64 (.load 2 272 8) (.bin .mul .W64 (.load 2 272
8) (.lit 2))) (.lit 8))`. -/
def S1940 : SState := ((((init [5456, 24, 280, 24] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4).withAlias
    (.load 0 688 8) 1 0).withAlias (.load 0 136 8) 2 0).withAlias (.bin .add .W64 (.load 2 264 8) (.bin .mul .W64
    (.bin .add .W64 (.load 2 272 8) (.bin .mul .W64 (.load 2 272 8) (.lit 2))) (.lit 8))) 3 0
/-- Walk `w1962` from directive 1962, `.LStack_open_open_247:`. -/
def S1962 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w1966` from directive 1966, `movq 16(%rsp), %rdi`. -/
def S1966 : SState := (init [5456] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4
/-- Walk `w1974` from directive 1974, `movq %r14, %r9`; regions 1 at `.load 0 688 8`, 2 at `.load 0 136 8`, 3 at
`.bin .add .W64 (.load 2 264 8) (.bin .mul .W64 (.bin .add .W64 (.load 2 272 8) (.bin .mul .W64 (.load 2 272
8) (.lit 2))) (.lit 8))`. -/
def S1974 : SState := ((((init [5456, 24, 280, 24] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 376)]).withAlign 0 4).withAlias
    (.load 0 688 8) 1 0).withAlias (.load 0 136 8) 2 0).withAlias (.bin .add .W64 (.load 2 264 8) (.bin .mul .W64
    (.bin .add .W64 (.load 2 272 8) (.bin .mul .W64 (.load 2 272 8) (.lit 2))) (.lit 8))) 3 0

sym_walk w1880 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1880 S1880
sym_walk w1883 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1883 S1883
sym_walk w1887 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1887 S1887
sym_walk w1892 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1892 S1892
sym_walk w1896 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1896 S1896
sym_walk w1904 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1904 S1904
sym_walk w1907 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1907 S1907
sym_walk w1924 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1924 S1924
sym_walk w1940 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1940 S1940
sym_walk w1962 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1962 S1962
sym_walk w1966 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1966 S1966
sym_walk w1974 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1974 S1974

theorem w1880_ok : (keeps w1880.S0 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1880.S0.reg .rsi == some (.lit 15) && w1880.S0.reg .rdi == some (.reg .r15) &&
    w1880.S0.reg .rsp == some (.ptr 0 24) && w1880.S0.reg .r13 == some (.ptr 0 336) &&
    loadSym w1880.S0.mem 0 24 8 == .retAddr && writesWithin w1880.S0 [(0, 24, 32)] &&
    w1880.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1883_ok : (keeps w1883.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1883.S0.reg .rdx == some (.load 0 128 8) && w1883.S0.reg .rsi == some (.reg .r15) &&
    w1883.S0.reg .rdi == some (.ptr 0 336) && w1883.S0.reg .rsp == some (.ptr 0 24) &&
    w1883.S0.reg .r13 == some (.ptr 0 336) && loadSym w1883.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1883.S0 [(0, 24, 32)] && w1883.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1887_ok : (keeps w1887.S0 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1887.S0.reg .rbx == some (.load 0 344 8) && w1887.S0.reg .rdx == some (.load 0 352 8) &&
    w1887.S0.reg .rsi == some (.load 0 344 8) && w1887.S0.reg .rdi == some (.ptr 0 224) &&
    w1887.S0.reg .rsp == some (.ptr 0 24) && w1887.S0.reg .r13 == some (.ptr 0 336) &&
    loadSym w1887.S0.mem 0 24 8 == .retAddr && writesWithin w1887.S0 [(0, 24, 32)] &&
    w1887.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1892_ok : (keeps w1892.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1892.S0.reg .rcx == some (.load 0 240 8) && w1892.S0.reg .rdx == some (.load 0 232 8) &&
    w1892.S0.reg .rsi == some (.reg .r12) && w1892.S0.reg .rdi == some (.load 0 72 8) &&
    w1892.S0.reg .rsp == some (.ptr 0 24) && w1892.S0.reg .r13 == some (.ptr 0 336) &&
    loadSym w1892.S0.mem 0 24 8 == .retAddr && loadSym w1892.S0.mem 0 144 8 == .load 0 240 8 &&
    loadSym w1892.S0.mem 0 168 8 == .load 0 232 8 &&
    writesWithin w1892.S0 [(0, 24, 32), (0, 144, 152), (0, 168, 176)] && w1892.S0.regions == [5456] &&
    keeps w1892.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1892.S1.reg .rdi == some (.reg .rbx) && w1892.S1.reg .rsp == some (.ptr 0 24) &&
    w1892.S1.reg .r13 == some (.ptr 0 336) && loadSym w1892.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1892.S1 [(0, 24, 32)] && w1892.S1.regions == [5456]) = true := by
  decide +kernel

theorem w1896_ok : (keeps w1896.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1896.S0.reg .rcx == some (.load 0 240 8) && w1896.S0.reg .rdx == some (.load 0 232 8) &&
    w1896.S0.reg .rsi == some (.reg .r12) && w1896.S0.reg .rdi == some (.load 0 72 8) &&
    w1896.S0.reg .rsp == some (.ptr 0 24) && w1896.S0.reg .r13 == some (.ptr 0 336) &&
    loadSym w1896.S0.mem 0 24 8 == .retAddr && loadSym w1896.S0.mem 0 144 8 == .load 0 240 8 &&
    loadSym w1896.S0.mem 0 168 8 == .load 0 232 8 &&
    writesWithin w1896.S0 [(0, 24, 32), (0, 144, 152), (0, 168, 176)] && w1896.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1904_ok : (keeps w1904.S0 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1904.S0.reg .rsi == some (.reg .rax) && w1904.S0.reg .rdi == some (.reg .r15) &&
    w1904.S0.reg .rsp == some (.ptr 0 24) && w1904.S0.reg .r13 == some (.ptr 0 336) &&
    loadSym w1904.S0.mem 0 24 8 == .retAddr && writesWithin w1904.S0 [(0, 24, 32)] &&
    w1904.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1907_ok : (keeps w1907.S0 [.rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1907.S0.reg .rax == some (.load 0 224 8) && w1907.S0.reg .rbx == some (.load 0 48 8) &&
    w1907.S0.reg .rsi == some (.lit 17) && w1907.S0.reg .rdi == some (.reg .r15) &&
    w1907.S0.reg .rbp == some (.ptr 0 376) && w1907.S0.reg .rsp == some (.ptr 0 24) &&
    w1907.S0.reg .r13 == some (.reg .rbp) && loadSym w1907.S0.mem 0 24 8 == .retAddr &&
    loadSym w1907.S0.mem 0 200 8 == .load 0 224 8 && loadSym w1907.S0.mem 0 1280 8 == .load 0 1352 8 &&
    loadSym w1907.S0.mem 0 1272 8 == .load 0 1344 8 && loadSym w1907.S0.mem 0 1264 8 == .load 0 1336 8 &&
    loadSym w1907.S0.mem 0 1256 8 == .load 0 1328 8 && loadSym w1907.S0.mem 0 1248 8 == .load 0 1320 8 &&
    loadSym w1907.S0.mem 0 1240 8 == .load 0 1312 8 && loadSym w1907.S0.mem 0 1232 8 == .load 0 1304 8 &&
    loadSym w1907.S0.mem 0 160 8 == .load 0 1296 8 &&
    writesWithin w1907.S0 [(0, 24, 32), (0, 160, 168), (0, 200, 208), (0, 1232, 1288)] &&
    w1907.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1924_ok : (
    keeps w1924.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1924.S0.reg .rbp == some (.ptr 0 376) && w1924.S0.reg .rsp == some (.ptr 0 32) && w1924.S0.mem == [] &&
    w1924.S0.regions == [5456, 8, 24, 280, 24] &&
    keeps w1924.S1 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
w1924.S1.reg .rax == some (.bin .merge .W8 (.lit 2305843009213693951) (.ite (.and (.not (.cmp .ult .W64 (.load 1 0 8)
      (.lit 2305843009213693951))) (.not (.cmp .eq .W64 (.load 1 0 8) (.lit 2305843009213693951)))) (.lit 1) (.lit
      0))) && w1924.S1.reg .rdi == some (.bin .mul .W64 (.load 1 0 8) (.lit 8)) &&
    w1924.S1.reg .rbp == some (.ptr 0 376) && w1924.S1.reg .rsp == some (.ptr 0 32) &&
    w1924.S1.reg .r14 == some (.load 1 0 8) && w1924.S1.mem == [] && w1924.S1.regions == [5456, 8, 24, 280, 24] &&
    keeps w1924.S2 [.rbx, .r8, .r9, .r10, .r11, .r12, .r15] &&
w1924.S2.reg .rax == some (.bin .merge .W8 (.lit 2305843009213693951) (.ite (.and (.not (.cmp .ult .W64 (.load 1 0 8)
      (.lit 2305843009213693951))) (.not (.cmp .eq .W64 (.load 1 0 8) (.lit 2305843009213693951)))) (.lit 1) (.lit
      0))) && w1924.S2.reg .rdx == some (.lit 8) && w1924.S2.reg .rsi == some (.lit 0) &&
    w1924.S2.reg .rdi == some (.bin .mul .W64 (.load 1 0 8) (.lit 8)) && w1924.S2.reg .rbp == some (.ptr 0 376) &&
    w1924.S2.reg .rsp == some (.ptr 0 32) && w1924.S2.reg .r13 == some (.lit 0) &&
    w1924.S2.reg .r14 == some (.load 1 0 8) && loadSym w1924.S2.mem 0 1312 8 == .lit 0 &&
    loadSym w1924.S2.mem 0 1304 8 == .lit 8 && loadSym w1924.S2.mem 0 1296 8 == .lit 0 &&
    writesWithin w1924.S2 [(0, 1296, 1320)] && w1924.S2.regions == [5456, 8, 24, 280, 24] &&
    keeps w1924.S3 [.r8, .r9, .r10, .r11, .r12, .r15] &&
    w1924.S3.reg .rax == some (.un .popcnt .W64 (.load 2 16 8)) && w1924.S3.reg .rbx == some (.load 2 16 8) &&
    w1924.S3.reg .rdx == some (.lit 8) && w1924.S3.reg .rsi == some (.lit 0) &&
    w1924.S3.reg .rdi == some (.bin .mul .W64 (.load 1 0 8) (.lit 8)) && w1924.S3.reg .rbp == some (.ptr 0 376) &&
    w1924.S3.reg .rsp == some (.ptr 0 32) && w1924.S3.reg .r13 == some (.lit 0) &&
    w1924.S3.reg .r14 == some (.load 1 0 8) && loadSym w1924.S3.mem 0 1312 8 == .lit 0 &&
    loadSym w1924.S3.mem 0 1304 8 == .lit 8 && loadSym w1924.S3.mem 0 1296 8 == .lit 0 &&
    writesWithin w1924.S3 [(0, 1296, 1320)] && w1924.S3.regions == [5456, 8, 24, 280, 24] &&
    keeps w1924.S4 [.r10, .r11] && w1924.S4.reg .rax == some (.load 0 120 8) &&
    w1924.S4.reg .rbx == some (.ptr 0 1296) && w1924.S4.reg .rcx == some (.ptr 0 336) &&
    w1924.S4.reg .rdx == some (.ptr 0 224) && w1924.S4.reg .rsi == some (.load 0 136 8) &&
    w1924.S4.reg .rdi == some (.ptr 0 1296) && w1924.S4.reg .rbp == some (.ptr 0 376) &&
    w1924.S4.reg .rsp == some (.ptr 0 8) && w1924.S4.reg .r8 == some (.lit 1) && w1924.S4.reg .r9 == some (.lit 1) &&
    w1924.S4.reg .r12 == some (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) &&
    w1924.S4.reg .r13 == some (.lit 0) && w1924.S4.reg .r14 == some (.load 0 136 8) &&
    w1924.S4.reg .r15 == some (.load 0 160 8) && loadSym w1924.S4.mem 0 8 8 == .retAddr &&
    loadSym w1924.S4.mem 0 16 8 == .lit 0 && loadSym w1924.S4.mem 0 352 8 == .load 0 120 8 &&
    loadSym w1924.S4.mem 0 344 8 == .load 0 96 8 && loadSym w1924.S4.mem 0 336 8 == .load 0 80 8 &&
loadSym w1924.S4.mem 0 240 8 == .ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8))
      (.load 0 88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8) &&
    loadSym w1924.S4.mem 0 232 8 == .load 0 72 8 && loadSym w1924.S4.mem 0 224 8 == .load 0 104 8 &&
    loadSym w1924.S4.mem 3 272 8 == .bin .add .W64 (.load 3 272 8) (.lit 1) &&
    loadSym w1924.S4.mem 4 8 8 == .lit 8 && loadSym w1924.S4.mem 4 0 8 == .lit 0 &&
    loadSym w1924.S4.mem 4 16 8 == .lit 0 && loadSym w1924.S4.mem 0 1312 8 == .lit 0 &&
    loadSym w1924.S4.mem 0 1304 8 == .lit 8 && loadSym w1924.S4.mem 0 1296 8 == .lit 0 &&
    loadSym w1924.S4.mem 0 608 8 == .lit 0 && loadSym w1924.S4.mem 0 600 8 == .lit 8 &&
    loadSym w1924.S4.mem 0 592 8 == .lit 0 && loadSym w1924.S4.mem 0 40 8 == .lit 0 &&
    loadSym w1924.S4.mem 0 56 8 == .lit 8 &&
writesWithin w1924.S4 [(0, 8, 24), (0, 40, 48), (0, 56, 64), (0, 224, 248), (0, 336, 360), (0, 592, 616), (0, 1296,
      1320), (3, 272, 280), (4, 0, 24)] && w1924.S4.regions == [5456, 8, 24, 280, 24] &&
    keeps w1924.S5 [.r8, .r9, .r10, .r11] && w1924.S5.reg .rax == some (.lit 9223372036854775808) &&
    w1924.S5.reg .rbx == some (.bin .add .W64 (.load 3 272 8) (.lit 1)) &&
w1924.S5.reg .rcx == some (.ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0
      88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8)) &&
    w1924.S5.reg .rdx == some (.lit 0) && w1924.S5.reg .rsi == some (.load 0 96 8) &&
    w1924.S5.reg .rdi == some (.load 0 136 8) && w1924.S5.reg .rbp == some (.ptr 0 376) &&
    w1924.S5.reg .rsp == some (.ptr 0 24) &&
    w1924.S5.reg .r12 == some (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) &&
    w1924.S5.reg .r13 == some (.lit 0) && w1924.S5.reg .r14 == some (.load 0 136 8) &&
    w1924.S5.reg .r15 == some (.load 0 160 8) && loadSym w1924.S5.mem 0 24 8 == .retAddr &&
loadSym w1924.S5.mem 0 88 8 == .ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load
      0 88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8) &&
    loadSym w1924.S5.mem 3 272 8 == .bin .add .W64 (.load 3 272 8) (.lit 1) &&
    loadSym w1924.S5.mem 4 8 8 == .lit 8 && loadSym w1924.S5.mem 4 0 8 == .lit 0 &&
    loadSym w1924.S5.mem 4 16 8 == .lit 0 && loadSym w1924.S5.mem 0 1312 8 == .lit 0 &&
    loadSym w1924.S5.mem 0 1304 8 == .lit 8 && loadSym w1924.S5.mem 0 1296 8 == .lit 0 &&
    loadSym w1924.S5.mem 0 608 8 == .lit 0 && loadSym w1924.S5.mem 0 600 8 == .lit 8 &&
    loadSym w1924.S5.mem 0 592 8 == .lit 0 && loadSym w1924.S5.mem 0 40 8 == .lit 0 &&
    loadSym w1924.S5.mem 0 56 8 == .lit 8 &&
writesWithin w1924.S5 [(0, 24, 32), (0, 40, 48), (0, 56, 64), (0, 88, 96), (0, 592, 616), (0, 1296, 1320), (3, 272,
      280), (4, 0, 24)] && w1924.S5.regions == [5456, 8, 24, 280, 24] &&
    keeps w1924.S6 [.r8, .r9, .r10, .r11, .r15] && w1924.S6.reg .rax == some (.lit 0) &&
    w1924.S6.reg .rbx == some (.load 3 272 8) && w1924.S6.reg .rcx == some (.lit 0) &&
    w1924.S6.reg .rdx == some (.lit 8) && w1924.S6.reg .rsi == some (.lit 0) &&
    w1924.S6.reg .rdi == some (.load 0 208 8) && w1924.S6.reg .rbp == some (.ptr 0 376) &&
    w1924.S6.reg .rsp == some (.ptr 0 24) && w1924.S6.reg .r12 == some (.load 0 712 8) &&
    w1924.S6.reg .r13 == some (.lit 0) && w1924.S6.reg .r14 == some (.load 0 136 8) &&
    loadSym w1924.S6.mem 0 24 8 == .retAddr && loadSym w1924.S6.mem 0 1312 8 == .lit 0 &&
    loadSym w1924.S6.mem 0 1304 8 == .lit 8 && loadSym w1924.S6.mem 0 1296 8 == .lit 0 &&
    loadSym w1924.S6.mem 0 608 8 == .lit 0 && loadSym w1924.S6.mem 0 600 8 == .lit 8 &&
    loadSym w1924.S6.mem 0 592 8 == .lit 0 && loadSym w1924.S6.mem 0 40 8 == .lit 0 &&
    loadSym w1924.S6.mem 0 56 8 == .lit 8 &&
    writesWithin w1924.S6 [(0, 24, 32), (0, 40, 48), (0, 56, 64), (0, 592, 616), (0, 1296, 1320)] &&
    w1924.S6.regions == [5456, 8, 24, 280, 24] && keeps w1924.S7 [.rbx, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1924.S7.reg .rax == some (.bin .sub .W64 (.load 0 40 8) (.lit 1)) && w1924.S7.reg .rdx == some (.lit 8) &&
    w1924.S7.reg .rsi == some (.lit 0) && w1924.S7.reg .rdi == some (.un .tzcnt .W64 (.load 0 40 8)) &&
    w1924.S7.reg .rbp == some (.ptr 0 376) && w1924.S7.reg .rsp == some (.ptr 0 32) &&
    w1924.S7.reg .r13 == some (.lit 0) && w1924.S7.reg .r14 == some (.load 1 0 8) &&
    loadSym w1924.S7.mem 0 48 8 == .un .tzcnt .W64 (.load 0 40 8) && loadSym w1924.S7.mem 0 112 8 == .load 1 0 8 &&
    loadSym w1924.S7.mem 0 40 8 == .bin .sub .W64 (.load 0 40 8) (.lit 1) &&
    loadSym w1924.S7.mem 0 1312 8 == .lit 0 && loadSym w1924.S7.mem 0 1304 8 == .lit 8 &&
    loadSym w1924.S7.mem 0 1296 8 == .lit 0 && writesWithin w1924.S7 [(0, 40, 56), (0, 112, 120), (0, 1296, 1320)] &&
    w1924.S7.regions == [5456, 8, 24, 280, 24] &&
    keeps w1924.S8 [.rbx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
w1924.S8.reg .rax == some (.bin .merge .W8 (.lit 2305843009213693951) (.ite (.and (.not (.cmp .ult .W64 (.load 1 0 8)
      (.lit 2305843009213693951))) (.not (.cmp .eq .W64 (.load 1 0 8) (.lit 2305843009213693951)))) (.lit 1) (.lit
      0))) && w1924.S8.reg .rsi == some (.lit 8) &&
    w1924.S8.reg .rdi == some (.bin .mul .W64 (.load 1 0 8) (.lit 8)) && w1924.S8.reg .rbp == some (.ptr 0 376) &&
    w1924.S8.reg .rsp == some (.ptr 0 24) && w1924.S8.reg .r14 == some (.load 1 0 8) &&
    loadSym w1924.S8.mem 0 24 8 == .retAddr && writesWithin w1924.S8 [(0, 24, 32)] &&
    w1924.S8.regions == [5456, 8, 24, 280, 24]) = true := by
  decide +kernel

theorem w1940_ok : (keeps w1940.S0 [.rax, .rbx, .rcx, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1940.S0.reg .rdx == some (.reg .rax) && w1940.S0.reg .rsi == some (.reg .r14) &&
    w1940.S0.reg .rbp == some (.ptr 0 376) && w1940.S0.reg .rsp == some (.ptr 0 32) && w1940.S0.mem == [] &&
    w1940.S0.regions == [5456, 24, 280, 24] &&
    keeps w1940.S1 [.rax, .rbx, .rcx, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1940.S1.reg .rdx == some (.reg .rax) && w1940.S1.reg .rsi == some (.reg .r14) &&
    w1940.S1.reg .rbp == some (.ptr 0 376) && w1940.S1.reg .rsp == some (.ptr 0 32) &&
    w1940.S1.reg .r13 == some (.lit 0) && loadSym w1940.S1.mem 0 1312 8 == .lit 0 &&
    loadSym w1940.S1.mem 0 1304 8 == .reg .rax && loadSym w1940.S1.mem 0 1296 8 == .reg .r14 &&
    writesWithin w1940.S1 [(0, 1296, 1320)] && w1940.S1.regions == [5456, 24, 280, 24] &&
    keeps w1940.S2 [.rcx, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1940.S2.reg .rax == some (.un .popcnt .W64 (.load 1 16 8)) && w1940.S2.reg .rbx == some (.load 1 16 8) &&
    w1940.S2.reg .rdx == some (.reg .rax) && w1940.S2.reg .rsi == some (.reg .r14) &&
    w1940.S2.reg .rbp == some (.ptr 0 376) && w1940.S2.reg .rsp == some (.ptr 0 32) &&
    w1940.S2.reg .r13 == some (.lit 0) && loadSym w1940.S2.mem 0 1312 8 == .lit 0 &&
    loadSym w1940.S2.mem 0 1304 8 == .reg .rax && loadSym w1940.S2.mem 0 1296 8 == .reg .r14 &&
    writesWithin w1940.S2 [(0, 1296, 1320)] && w1940.S2.regions == [5456, 24, 280, 24] &&
    keeps w1940.S3 [.r10, .r11] && w1940.S3.reg .rax == some (.load 0 120 8) &&
    w1940.S3.reg .rbx == some (.ptr 0 1296) && w1940.S3.reg .rcx == some (.ptr 0 336) &&
    w1940.S3.reg .rdx == some (.ptr 0 224) && w1940.S3.reg .rsi == some (.load 0 136 8) &&
    w1940.S3.reg .rdi == some (.ptr 0 1296) && w1940.S3.reg .rbp == some (.ptr 0 376) &&
    w1940.S3.reg .rsp == some (.ptr 0 8) && w1940.S3.reg .r8 == some (.lit 1) && w1940.S3.reg .r9 == some (.lit 1) &&
    w1940.S3.reg .r12 == some (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) &&
    w1940.S3.reg .r13 == some (.lit 0) && w1940.S3.reg .r14 == some (.load 0 136 8) &&
    w1940.S3.reg .r15 == some (.load 0 160 8) && loadSym w1940.S3.mem 0 8 8 == .retAddr &&
    loadSym w1940.S3.mem 0 16 8 == .lit 0 && loadSym w1940.S3.mem 0 352 8 == .load 0 120 8 &&
    loadSym w1940.S3.mem 0 344 8 == .load 0 96 8 && loadSym w1940.S3.mem 0 336 8 == .load 0 80 8 &&
loadSym w1940.S3.mem 0 240 8 == .ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8))
      (.load 0 88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8) &&
    loadSym w1940.S3.mem 0 232 8 == .load 0 72 8 && loadSym w1940.S3.mem 0 224 8 == .load 0 104 8 &&
    loadSym w1940.S3.mem 2 272 8 == .bin .add .W64 (.load 2 272 8) (.lit 1) &&
    loadSym w1940.S3.mem 3 8 8 == .lit 8 && loadSym w1940.S3.mem 3 0 8 == .lit 0 &&
    loadSym w1940.S3.mem 3 16 8 == .lit 0 && loadSym w1940.S3.mem 0 1312 8 == .lit 0 &&
    loadSym w1940.S3.mem 0 1304 8 == .lit 8 && loadSym w1940.S3.mem 0 1296 8 == .lit 0 &&
    loadSym w1940.S3.mem 0 608 8 == .lit 0 && loadSym w1940.S3.mem 0 600 8 == .lit 8 &&
    loadSym w1940.S3.mem 0 592 8 == .lit 0 && loadSym w1940.S3.mem 0 40 8 == .reg .r14 &&
    loadSym w1940.S3.mem 0 56 8 == .reg .rax &&
writesWithin w1940.S3 [(0, 8, 24), (0, 40, 48), (0, 56, 64), (0, 224, 248), (0, 336, 360), (0, 592, 616), (0, 1296,
      1320), (2, 272, 280), (3, 0, 24)] && w1940.S3.regions == [5456, 24, 280, 24] &&
    keeps w1940.S4 [.r8, .r9, .r10, .r11] && w1940.S4.reg .rax == some (.lit 9223372036854775808) &&
    w1940.S4.reg .rbx == some (.bin .add .W64 (.load 2 272 8) (.lit 1)) &&
w1940.S4.reg .rcx == some (.ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0
      88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8)) &&
    w1940.S4.reg .rdx == some (.lit 0) && w1940.S4.reg .rsi == some (.load 0 96 8) &&
    w1940.S4.reg .rdi == some (.load 0 136 8) && w1940.S4.reg .rbp == some (.ptr 0 376) &&
    w1940.S4.reg .rsp == some (.ptr 0 24) &&
    w1940.S4.reg .r12 == some (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) &&
    w1940.S4.reg .r13 == some (.lit 0) && w1940.S4.reg .r14 == some (.load 0 136 8) &&
    w1940.S4.reg .r15 == some (.load 0 160 8) && loadSym w1940.S4.mem 0 24 8 == .retAddr &&
loadSym w1940.S4.mem 0 88 8 == .ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load
      0 88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8) &&
    loadSym w1940.S4.mem 2 272 8 == .bin .add .W64 (.load 2 272 8) (.lit 1) &&
    loadSym w1940.S4.mem 3 8 8 == .lit 8 && loadSym w1940.S4.mem 3 0 8 == .lit 0 &&
    loadSym w1940.S4.mem 3 16 8 == .lit 0 && loadSym w1940.S4.mem 0 1312 8 == .lit 0 &&
    loadSym w1940.S4.mem 0 1304 8 == .lit 8 && loadSym w1940.S4.mem 0 1296 8 == .lit 0 &&
    loadSym w1940.S4.mem 0 608 8 == .lit 0 && loadSym w1940.S4.mem 0 600 8 == .lit 8 &&
    loadSym w1940.S4.mem 0 592 8 == .lit 0 && loadSym w1940.S4.mem 0 40 8 == .reg .r14 &&
    loadSym w1940.S4.mem 0 56 8 == .reg .rax &&
writesWithin w1940.S4 [(0, 24, 32), (0, 40, 48), (0, 56, 64), (0, 88, 96), (0, 592, 616), (0, 1296, 1320), (2, 272,
      280), (3, 0, 24)] && w1940.S4.regions == [5456, 24, 280, 24] && keeps w1940.S5 [.r8, .r9, .r10, .r11, .r15] &&
    w1940.S5.reg .rax == some (.lit 0) && w1940.S5.reg .rbx == some (.load 2 272 8) &&
    w1940.S5.reg .rcx == some (.lit 0) && w1940.S5.reg .rdx == some (.reg .rax) &&
    w1940.S5.reg .rsi == some (.reg .r14) && w1940.S5.reg .rdi == some (.load 0 208 8) &&
    w1940.S5.reg .rbp == some (.ptr 0 376) && w1940.S5.reg .rsp == some (.ptr 0 24) &&
    w1940.S5.reg .r12 == some (.load 0 712 8) && w1940.S5.reg .r13 == some (.lit 0) &&
    w1940.S5.reg .r14 == some (.load 0 136 8) && loadSym w1940.S5.mem 0 24 8 == .retAddr &&
    loadSym w1940.S5.mem 0 1312 8 == .lit 0 && loadSym w1940.S5.mem 0 1304 8 == .lit 8 &&
    loadSym w1940.S5.mem 0 1296 8 == .lit 0 && loadSym w1940.S5.mem 0 608 8 == .lit 0 &&
    loadSym w1940.S5.mem 0 600 8 == .lit 8 && loadSym w1940.S5.mem 0 592 8 == .lit 0 &&
    loadSym w1940.S5.mem 0 40 8 == .reg .r14 && loadSym w1940.S5.mem 0 56 8 == .reg .rax &&
    writesWithin w1940.S5 [(0, 24, 32), (0, 40, 48), (0, 56, 64), (0, 592, 616), (0, 1296, 1320)] &&
    w1940.S5.regions == [5456, 24, 280, 24] && keeps w1940.S6 [.rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1940.S6.reg .rax == some (.bin .sub .W64 (.load 0 40 8) (.lit 1)) && w1940.S6.reg .rdx == some (.reg .rax) &&
    w1940.S6.reg .rsi == some (.reg .r14) && w1940.S6.reg .rdi == some (.un .tzcnt .W64 (.load 0 40 8)) &&
    w1940.S6.reg .rbp == some (.ptr 0 376) && w1940.S6.reg .rsp == some (.ptr 0 32) &&
    w1940.S6.reg .r13 == some (.lit 0) && loadSym w1940.S6.mem 0 48 8 == .un .tzcnt .W64 (.load 0 40 8) &&
    loadSym w1940.S6.mem 0 112 8 == .reg .r14 &&
    loadSym w1940.S6.mem 0 40 8 == .bin .sub .W64 (.load 0 40 8) (.lit 1) &&
    loadSym w1940.S6.mem 0 1312 8 == .lit 0 && loadSym w1940.S6.mem 0 1304 8 == .reg .rax &&
    loadSym w1940.S6.mem 0 1296 8 == .reg .r14 &&
    writesWithin w1940.S6 [(0, 40, 56), (0, 112, 120), (0, 1296, 1320)] &&
    w1940.S6.regions == [5456, 24, 280, 24]) = true := by
  decide +kernel

theorem w1962_ok : (keeps w1962.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w1962.S0.reg .rdi == some (.reg .r15) && w1962.S0.reg .rbp == some (.ptr 0 376) &&
    w1962.S0.reg .rsp == some (.ptr 0 24) && w1962.S0.reg .r12 == some (.reg .rdx) &&
    loadSym w1962.S0.mem 0 24 8 == .retAddr && writesWithin w1962.S0 [(0, 24, 32)] &&
    w1962.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1966_ok : (keeps w1966.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1966.S0.reg .rdi == some (.load 0 48 8) && w1966.S0.reg .rbp == some (.ptr 0 376) &&
    w1966.S0.reg .rsp == some (.ptr 0 32) && w1966.S0.mem == [] && w1966.S0.regions == [5456] &&
    keeps w1966.S1 [.rcx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] && w1966.S1.reg .rax == some (.lit 128) &&
    w1966.S1.reg .rbx == some (.reg .rdx) && w1966.S1.reg .rdx == some (.lit 0) &&
    w1966.S1.reg .rdi == some (.load 0 48 8) && w1966.S1.reg .rbp == some (.ptr 0 376) &&
    w1966.S1.reg .rsp == some (.ptr 0 32) && w1966.S1.reg .r15 == some (.reg .rax) && w1966.S1.mem == [] &&
    w1966.S1.regions == [5456]) = true := by
  decide +kernel

theorem w1974_ok : (keeps w1974.S0 [.rax, .rbx, .rcx, .rdi, .r8, .r10, .r11, .r12, .r14, .r15] &&
    w1974.S0.reg .rdx == some (.load 0 1304 8) && w1974.S0.reg .rsi == some (.load 0 1296 8) &&
    w1974.S0.reg .rbp == some (.ptr 0 376) && w1974.S0.reg .rsp == some (.ptr 0 32) &&
w1974.S0.reg .r9 == some (.ite (.cmp .ult .W64 (.reg .rax) (.bin .sub .W64 (.reg .r14) (.reg .r13))) (.reg .rax) (.bin
      .sub .W64 (.reg .r14) (.reg .r13))) && w1974.S0.reg .r13 == some (.reg .r14) && w1974.S0.mem == [] &&
    w1974.S0.regions == [5456, 24, 280, 24] && keeps w1974.S1 [.rcx, .rdi, .r8, .r10, .r11, .r12, .r14, .r15] &&
    w1974.S1.reg .rax == some (.un .popcnt .W64 (.load 1 16 8)) && w1974.S1.reg .rbx == some (.load 1 16 8) &&
    w1974.S1.reg .rdx == some (.load 0 1304 8) && w1974.S1.reg .rsi == some (.load 0 1296 8) &&
    w1974.S1.reg .rbp == some (.ptr 0 376) && w1974.S1.reg .rsp == some (.ptr 0 32) &&
w1974.S1.reg .r9 == some (.ite (.cmp .ult .W64 (.reg .rax) (.bin .sub .W64 (.reg .r14) (.reg .r13))) (.reg .rax) (.bin
      .sub .W64 (.reg .r14) (.reg .r13))) && w1974.S1.reg .r13 == some (.reg .r14) && w1974.S1.mem == [] &&
    w1974.S1.regions == [5456, 24, 280, 24] && keeps w1974.S2 [.rcx, .rdi, .r8, .r10, .r11, .r12, .r14, .r15] &&
    w1974.S2.reg .rax == some (.lit 164703072086692425) && w1974.S2.reg .rbx == some (.load 1 16 8) &&
    w1974.S2.reg .rdx == some (.load 0 1304 8) && w1974.S2.reg .rsi == some (.load 0 1296 8) &&
    w1974.S2.reg .rbp == some (.ptr 0 376) && w1974.S2.reg .rsp == some (.ptr 0 32) &&
w1974.S2.reg .r9 == some (.ite (.cmp .ult .W64 (.reg .rax) (.bin .sub .W64 (.reg .r14) (.reg .r13))) (.reg .rax) (.bin
      .sub .W64 (.reg .r14) (.reg .r13))) && w1974.S2.reg .r13 == some (.reg .r14) && w1974.S2.mem == [] &&
    w1974.S2.regions == [5456, 24, 280, 24] && keeps w1974.S3 [.r10, .r11] &&
    w1974.S3.reg .rax == some (.load 0 120 8) && w1974.S3.reg .rbx == some (.ptr 0 1296) &&
    w1974.S3.reg .rcx == some (.ptr 0 336) && w1974.S3.reg .rdx == some (.ptr 0 224) &&
    w1974.S3.reg .rsi == some (.load 0 136 8) && w1974.S3.reg .rdi == some (.ptr 0 1296) &&
    w1974.S3.reg .rbp == some (.ptr 0 376) && w1974.S3.reg .rsp == some (.ptr 0 8) &&
    w1974.S3.reg .r8 == some (.lit 1) && w1974.S3.reg .r9 == some (.lit 1) &&
    w1974.S3.reg .r12 == some (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) &&
    w1974.S3.reg .r13 == some (.reg .r14) && w1974.S3.reg .r14 == some (.load 0 136 8) &&
    w1974.S3.reg .r15 == some (.load 0 160 8) && loadSym w1974.S3.mem 0 8 8 == .retAddr &&
    loadSym w1974.S3.mem 0 16 8 == .lit 0 && loadSym w1974.S3.mem 0 352 8 == .load 0 120 8 &&
    loadSym w1974.S3.mem 0 344 8 == .load 0 96 8 && loadSym w1974.S3.mem 0 336 8 == .load 0 80 8 &&
loadSym w1974.S3.mem 0 240 8 == .ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8))
      (.load 0 88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8) &&
    loadSym w1974.S3.mem 0 232 8 == .load 0 72 8 && loadSym w1974.S3.mem 0 224 8 == .load 0 104 8 &&
    loadSym w1974.S3.mem 2 272 8 == .bin .add .W64 (.load 2 272 8) (.lit 1) &&
    loadSym w1974.S3.mem 3 8 8 == .lit 8 && loadSym w1974.S3.mem 3 0 8 == .lit 0 &&
    loadSym w1974.S3.mem 3 16 8 == .lit 0 && loadSym w1974.S3.mem 0 1312 8 == .lit 0 &&
    loadSym w1974.S3.mem 0 1304 8 == .lit 8 && loadSym w1974.S3.mem 0 1296 8 == .lit 0 &&
    loadSym w1974.S3.mem 0 608 8 == .lit 0 && loadSym w1974.S3.mem 0 600 8 == .lit 8 &&
    loadSym w1974.S3.mem 0 592 8 == .lit 0 && loadSym w1974.S3.mem 0 40 8 == .load 0 1296 8 &&
    loadSym w1974.S3.mem 0 56 8 == .load 0 1304 8 &&
writesWithin w1974.S3 [(0, 8, 24), (0, 40, 48), (0, 56, 64), (0, 224, 248), (0, 336, 360), (0, 592, 616), (0, 1296,
      1320), (2, 272, 280), (3, 0, 24)] && w1974.S3.regions == [5456, 24, 280, 24] &&
    keeps w1974.S4 [.r8, .r10, .r11] && w1974.S4.reg .rax == some (.lit 9223372036854775808) &&
    w1974.S4.reg .rbx == some (.bin .add .W64 (.load 2 272 8) (.lit 1)) &&
w1974.S4.reg .rcx == some (.ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0
      88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8)) &&
    w1974.S4.reg .rdx == some (.lit 0) && w1974.S4.reg .rsi == some (.load 0 96 8) &&
    w1974.S4.reg .rdi == some (.load 0 136 8) && w1974.S4.reg .rbp == some (.ptr 0 376) &&
    w1974.S4.reg .rsp == some (.ptr 0 24) &&
w1974.S4.reg .r9 == some (.ite (.cmp .ult .W64 (.reg .rax) (.bin .sub .W64 (.reg .r14) (.reg .r13))) (.reg .rax) (.bin
      .sub .W64 (.reg .r14) (.reg .r13))) &&
    w1974.S4.reg .r12 == some (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) &&
    w1974.S4.reg .r13 == some (.reg .r14) && w1974.S4.reg .r14 == some (.load 0 136 8) &&
    w1974.S4.reg .r15 == some (.load 0 160 8) && loadSym w1974.S4.mem 0 24 8 == .retAddr &&
loadSym w1974.S4.mem 0 88 8 == .ite (.cmp .ult .W64 (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load
      0 88 8)) (.bin .shr .W64 (.lit 9223372036854775808) (.load 0 152 8)) (.load 0 88 8) &&
    loadSym w1974.S4.mem 2 272 8 == .bin .add .W64 (.load 2 272 8) (.lit 1) &&
    loadSym w1974.S4.mem 3 8 8 == .lit 8 && loadSym w1974.S4.mem 3 0 8 == .lit 0 &&
    loadSym w1974.S4.mem 3 16 8 == .lit 0 && loadSym w1974.S4.mem 0 1312 8 == .lit 0 &&
    loadSym w1974.S4.mem 0 1304 8 == .lit 8 && loadSym w1974.S4.mem 0 1296 8 == .lit 0 &&
    loadSym w1974.S4.mem 0 608 8 == .lit 0 && loadSym w1974.S4.mem 0 600 8 == .lit 8 &&
    loadSym w1974.S4.mem 0 592 8 == .lit 0 && loadSym w1974.S4.mem 0 40 8 == .load 0 1296 8 &&
    loadSym w1974.S4.mem 0 56 8 == .load 0 1304 8 &&
writesWithin w1974.S4 [(0, 24, 32), (0, 40, 48), (0, 56, 64), (0, 88, 96), (0, 592, 616), (0, 1296, 1320), (2, 272,
      280), (3, 0, 24)] && w1974.S4.regions == [5456, 24, 280, 24] && keeps w1974.S5 [.r8, .r10, .r11, .r15] &&
    w1974.S5.reg .rax == some (.lit 0) && w1974.S5.reg .rbx == some (.load 2 272 8) &&
    w1974.S5.reg .rcx == some (.lit 0) && w1974.S5.reg .rdx == some (.load 0 1304 8) &&
    w1974.S5.reg .rsi == some (.load 0 1296 8) && w1974.S5.reg .rdi == some (.load 0 208 8) &&
    w1974.S5.reg .rbp == some (.ptr 0 376) && w1974.S5.reg .rsp == some (.ptr 0 24) &&
w1974.S5.reg .r9 == some (.ite (.cmp .ult .W64 (.reg .rax) (.bin .sub .W64 (.reg .r14) (.reg .r13))) (.reg .rax) (.bin
      .sub .W64 (.reg .r14) (.reg .r13))) && w1974.S5.reg .r12 == some (.load 0 712 8) &&
    w1974.S5.reg .r13 == some (.reg .r14) && w1974.S5.reg .r14 == some (.load 0 136 8) &&
    loadSym w1974.S5.mem 0 24 8 == .retAddr && loadSym w1974.S5.mem 0 1312 8 == .lit 0 &&
    loadSym w1974.S5.mem 0 1304 8 == .lit 8 && loadSym w1974.S5.mem 0 1296 8 == .lit 0 &&
    loadSym w1974.S5.mem 0 608 8 == .lit 0 && loadSym w1974.S5.mem 0 600 8 == .lit 8 &&
    loadSym w1974.S5.mem 0 592 8 == .lit 0 && loadSym w1974.S5.mem 0 40 8 == .load 0 1296 8 &&
    loadSym w1974.S5.mem 0 56 8 == .load 0 1304 8 &&
    writesWithin w1974.S5 [(0, 24, 32), (0, 40, 48), (0, 56, 64), (0, 592, 616), (0, 1296, 1320)] &&
    w1974.S5.regions == [5456, 24, 280, 24] && keeps w1974.S6 [.r10, .r11] && w1974.S6.reg .rax == some (.lit 0) &&
    w1974.S6.reg .rbx == some (.bin .sub .W64 (.load 0 712 8) (.load 0 704 8)) &&
    w1974.S6.reg .rdx == some (.load 0 1304 8) && w1974.S6.reg .rsi == some (.load 0 672 8) &&
    w1974.S6.reg .rdi == some (.bin .mul .W64 (.bin .sub .W64 (.load 0 712 8) (.load 0 704 8)) (.lit 8)) &&
    w1974.S6.reg .rbp == some (.ptr 0 376) && w1974.S6.reg .rsp == some (.ptr 0 32) &&
    w1974.S6.reg .r8 == some (.load 0 696 8) &&
w1974.S6.reg .r9 == some (.ite (.cmp .ult .W64 (.reg .rax) (.bin .sub .W64 (.reg .r14) (.reg .r13))) (.reg .rax) (.bin
      .sub .W64 (.reg .r14) (.reg .r13))) && w1974.S6.reg .r12 == some (.load 0 712 8) &&
    w1974.S6.reg .r13 == some (.reg .r14) && w1974.S6.reg .r14 == some (.un .tzcnt .W64 (.load 1 16 8)) &&
    w1974.S6.reg .r15 == some (.load 0 704 8) &&
    loadSym w1974.S6.mem 0 936 8 == .bin .add .W64 (.lit 16) (.load 0 688 8) &&
    loadSym w1974.S6.mem 0 112 8 == .load 0 712 8 && loadSym w1974.S6.mem 0 944 8 == .load 0 664 8 &&
    loadSym w1974.S6.mem 0 952 8 == .bin .shl .W32 (.un .trunc .W32 (.un .tzcnt .W64 (.load 1 16 8))) (.lit 5) &&
    loadSym w1974.S6.mem 0 184 8 == .lit 8 && loadSym w1974.S6.mem 0 608 8 == .lit 0 &&
    loadSym w1974.S6.mem 0 600 8 == .lit 8 && loadSym w1974.S6.mem 0 592 8 == .lit 0 &&
    loadSym w1974.S6.mem 0 40 8 == .load 0 1296 8 && loadSym w1974.S6.mem 0 56 8 == .load 0 1304 8 &&
    writesWithin w1974.S6 [(0, 40, 48), (0, 56, 64), (0, 112, 120), (0, 184, 193), (0, 592, 616), (0, 936, 960)] &&
    w1974.S6.regions == [5456, 24, 280, 24] && keeps w1974.S7 [.rcx, .r8, .r10, .r11, .r14, .r15] &&
    w1974.S7.reg .rax == some (.lit 164703072086692425) && w1974.S7.reg .rbx == some (.load 1 16 8) &&
    w1974.S7.reg .rdx == some (.load 0 1304 8) && w1974.S7.reg .rsi == some (.lit 8) &&
    w1974.S7.reg .rdi == some (.bin .mul .W64 (.reg .r14) (.lit 56)) && w1974.S7.reg .rbp == some (.ptr 0 376) &&
    w1974.S7.reg .rsp == some (.ptr 0 24) &&
w1974.S7.reg .r9 == some (.ite (.cmp .ult .W64 (.reg .rax) (.bin .sub .W64 (.reg .r14) (.reg .r13))) (.reg .rax) (.bin
      .sub .W64 (.reg .r14) (.reg .r13))) && w1974.S7.reg .r12 == some (.load 0 712 8) &&
    w1974.S7.reg .r13 == some (.reg .r14) && loadSym w1974.S7.mem 0 24 8 == .retAddr &&
    loadSym w1974.S7.mem 0 40 8 == .load 0 1296 8 && loadSym w1974.S7.mem 0 56 8 == .load 0 1304 8 &&
    writesWithin w1974.S7 [(0, 24, 32), (0, 40, 48), (0, 56, 64)] && w1974.S7.regions == [5456, 24, 280, 24] &&
    keeps w1974.S8 [.rax, .rbx, .rcx, .rdi, .r8, .r10, .r11, .r12, .r13, .r15] &&
    w1974.S8.reg .rdx == some (.reg .r12) && w1974.S8.reg .rsi == some (.load 0 1296 8) &&
    w1974.S8.reg .rbp == some (.lit 0) && w1974.S8.reg .rsp == some (.ptr 0 32) &&
w1974.S8.reg .r9 == some (.ite (.cmp .ult .W64 (.reg .rax) (.bin .sub .W64 (.reg .r14) (.reg .r13))) (.reg .rax) (.bin
      .sub .W64 (.reg .r14) (.reg .r13))) && w1974.S8.reg .r14 == some (.lit 0) && w1974.S8.mem == [] &&
    w1974.S8.regions == [5456, 24, 280, 24]) = true := by
  decide +kernel

end

end X86.Pilot.StackOpenWalksW11
