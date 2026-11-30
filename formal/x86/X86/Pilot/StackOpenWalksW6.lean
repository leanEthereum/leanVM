module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym

/-!
# `stack_open::open`: the walks from directives 1152 to 1392

From `scripts/walkgen.py Stack_open_open` (its draft's walks starting in this range, the cuts of the whole function).
Region 0 is the stack, 5456 bytes up to the return address's end (the body's RSP, `B m`, at 32), each walk's decided
check (`wI_ok`) its leaves' registers, writes and regions.
-/

namespace X86.Pilot.StackOpenWalksW6

open X86.Sym X86.Code.F.Stack_open_open

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w1152` from directive 1152, `subq %rdx, %rbx`. -/
def S1152 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1171` from directive 1171, `.LStack_open_open_126:`. -/
def S1171 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1177` from directive 1177, `cmpq %rbp, %rdx`. -/
def S1177 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1185` from directive 1185, `movq 8(%rsp), %rdi`. -/
def S1185 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1190` from directive 1190, `movq %rdx, %r9`. -/
def S1190 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1197` from directive 1197, `movq 48(%rsp), %rdi`. -/
def S1197 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1202` from directive 1202, `movq %rdx, %r9`. -/
def S1202 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1209` from directive 1209, `addq $2, %r15`. -/
def S1209 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1220` from directive 1220, `.LStack_open_open_130:`. -/
def S1220 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1233` from directive 1233, `movq %r14, %rdi`. -/
def S1233 : SState := (init [5456] [(.r12, .ptr 0 336), (.r14, .ptr 0 872), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1235` from directive 1235, `movq 1296(%rsp), %rax`. -/
def S1235 : SState := (init [5456] [(.r12, .ptr 0 336), (.r14, .ptr 0 872), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1247` from directive 1247, `leaq 456(%rsp), %rdi`. -/
def S1247 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1249` from directive 1249, `cmpq $1, %rax`. -/
def S1249 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1266` from directive 1266, `cmpq $1, %rax`. -/
def S1266 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1283` from directive 1283, `testq %rax, %rax`. -/
def S1283 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1292` from directive 1292, `.LStack_open_open_139:`; regions 1 at `.bin .add .W64 (.reg .r13) (.reg
.r12)` -16. -/
def S1292 : SState := ((init [5456, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .r13)
    (.reg .r12)) 1 16
/-- Walk `w1309` from directive 1309, `movq %rbp, %r14`; regions 1 at `.bin .add .W64 (.reg .r13) (.reg .r12)`
-24. -/
def S1309 : SState := ((init [5456, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .r13)
    (.reg .r12)) 1 24
/-- Walk `w1322` from directive 1322, `movq %rbp, %rdx`. -/
def S1322 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1330` from directive 1330, `movl $128, %edx`. -/
def S1330 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1335` from directive 1335, `movq 576(%rsp), %rax`; regions 1 at `.bin .add .W64 (.reg .r13) (.reg
.r12)` -8, 2 at `.bin .add .W64 (.load 0 40 8) (.reg .r12)` -80. -/
def S1335 : SState := (((init [5456, 16, 88] [(.rbx, .ptr 0 272), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin
    .add .W64 (.reg .r13) (.reg .r12)) 1 8).withAlias (.bin .add .W64 (.load 0 40 8) (.reg .r12)) 2 80
/-- Walk `w1392` from directive 1392, `movq %rax, %rcx`. -/
def S1392 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4

sym_walk w1152 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1152 S1152
sym_walk w1171 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1171 S1171
sym_walk w1177 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1177 S1177
sym_walk w1185 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1185 S1185
sym_walk w1190 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1190 S1190
sym_walk w1197 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1197 S1197
sym_walk w1202 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1202 S1202
sym_walk w1209 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1209 S1209
sym_walk w1220 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1220 S1220
sym_walk w1233 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1233 S1233
sym_walk w1235 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1235 S1235
sym_walk w1247 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1247 S1247
sym_walk w1249 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1249 S1249
sym_walk w1266 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1266 S1266
sym_walk w1283 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1283 S1283
sym_walk w1292 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1292 S1292
sym_walk w1309 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1309 S1309
sym_walk w1322 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1322 S1322
sym_walk w1330 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1330 S1330
sym_walk w1335 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1335 S1335
sym_walk w1392 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1392 S1392

theorem w1152_ok : (keeps w1152.S0 [.rbp, .r8, .r9, .r10, .r11, .r13] && w1152.S0.reg .rax == some (.load 0 240 8) &&
    w1152.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.reg .rdx)) && w1152.S0.reg .rcx == some (.ptr 0 800) &&
    w1152.S0.reg .rdx == some (.ptr 0 336) && w1152.S0.reg .rsi == some (.ptr 0 872) &&
    w1152.S0.reg .rdi == some (.ptr 0 1296) && w1152.S0.reg .rsp == some (.ptr 0 24) &&
    w1152.S0.reg .r12 == some (.ptr 0 336) && w1152.S0.reg .r14 == some (.ptr 0 872) &&
    w1152.S0.reg .r15 == some (.bin .add .W64 (.load 0 184 8) (.lit 1)) && loadSym w1152.S0.mem 0 24 8 == .retAddr &&
    loadSym w1152.S0.mem 0 832 8 == .load 0 232 8 && loadSym w1152.S0.mem 0 824 8 == .load 0 224 8 &&
    loadSym w1152.S0.mem 0 840 8 == .load 0 240 8 && writesWithin w1152.S0 [(0, 24, 32), (0, 824, 848)] &&
    w1152.S0.regions == [5456] &&
    keeps w1152.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1152.S1.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.reg .rdx)) &&
    w1152.S1.reg .rdi == some (.load 0 832 8) && w1152.S1.reg .rsp == some (.ptr 0 24) &&
    w1152.S1.reg .r15 == some (.load 0 184 8) && loadSym w1152.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1152.S1 [(0, 24, 32)] && w1152.S1.regions == [5456] &&
    keeps w1152.S2 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
w1152.S2.reg .rax == some (.bin .add .W64 (.bin .shl .W64 (.reg .r15) (.lit 11)) (.bin .shl .W64 (.load 0 48 8) (.lit
      4))) && w1152.S2.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.reg .rdx)) &&
    w1152.S2.reg .rsp == some (.ptr 0 32) && w1152.S2.reg .r12 == some (.lit 0) &&
    w1152.S2.reg .r13 == some (.load 0 232 8) && w1152.S2.reg .r15 == some (.lit 0) &&
loadSym w1152.S2.mem 0 48 8 == .bin .add .W64 (.bin .shl .W64 (.reg .r15) (.lit 11)) (.bin .shl .W64 (.load 0 48 8)
      (.lit 4)) && loadSym w1152.S2.mem 0 96 8 == .load 0 864 8 && loadSym w1152.S2.mem 0 80 8 == .load 0 856 8 &&
    loadSym w1152.S2.mem 0 56 8 == .load 0 840 8 && loadSym w1152.S2.mem 0 40 8 == .load 0 832 8 &&
    writesWithin w1152.S2 [(0, 40, 64), (0, 80, 88), (0, 96, 104)] && w1152.S2.regions == [5456]) = true := by
  decide +kernel

theorem w1171_ok : (csOk w1171.S0 && keeps w1171.S0 [.rax, .r8, .r9, .r10, .r11] &&
    w1171.S0.reg .rcx == some (.bin .add .W64 (.reg .r15) (.lit 1)) && w1171.S0.reg .rdx == some (.reg .rbp) &&
    w1171.S0.reg .rsi == some (.load 0 56 8) && w1171.S0.reg .rdi == some (.load 0 40 8) &&
    w1171.S0.reg .rsp == some (.ptr 0 24) && loadSym w1171.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1171.S0 [(0, 24, 32)] && w1171.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1177_ok : (csOk w1177.S0 && keeps w1177.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1177.S0.reg .rsp == some (.ptr 0 32) && w1177.S0.mem == [] && w1177.S0.regions == [5456] &&
    keeps w1177.S1 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1177.S1.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.reg .rbp)) &&
    w1177.S1.reg .rdx == some (.bin .shl .W64 (.reg .rdx) (.lit 4)) && w1177.S1.reg .rsi == some (.reg .rax) &&
    w1177.S1.reg .rdi == some (.reg .r13) && w1177.S1.reg .rsp == some (.ptr 0 24) &&
    w1177.S1.reg .r14 == some (.bin .add .W64 (.reg .r12) (.lit 1)) && loadSym w1177.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1177.S1 [(0, 24, 32)] && w1177.S1.regions == [5456]) = true := by
  decide +kernel

theorem w1185_ok : (csOk w1185.S0 && keeps w1185.S0 [.rax, .r8, .r9, .r10, .r11] &&
    w1185.S0.reg .rcx == some (.reg .r15) && w1185.S0.reg .rdx == some (.reg .rbp) &&
    w1185.S0.reg .rsi == some (.load 0 56 8) && w1185.S0.reg .rdi == some (.load 0 40 8) &&
    w1185.S0.reg .rsp == some (.ptr 0 24) && loadSym w1185.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1185.S0 [(0, 24, 32)] && w1185.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1190_ok : (csOk w1190.S0 && keeps w1190.S0 [.rax, .r10, .r11] &&
    w1190.S0.reg .rcx == some (.load 0 112 8) && w1190.S0.reg .rdx == some (.load 0 72 8) &&
    w1190.S0.reg .rsi == some (.reg .rbp) && w1190.S0.reg .rdi == some (.reg .r13) &&
    w1190.S0.reg .rsp == some (.ptr 0 24) && w1190.S0.reg .r8 == some (.reg .rax) &&
    w1190.S0.reg .r9 == some (.reg .rdx) && loadSym w1190.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1190.S0 [(0, 24, 32)] && w1190.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1197_ok : (csOk w1197.S0 && keeps w1197.S0 [.rax, .r8, .r9, .r10, .r11] &&
    w1197.S0.reg .rcx == some (.reg .r12) && w1197.S0.reg .rdx == some (.reg .rbp) &&
    w1197.S0.reg .rsi == some (.load 0 96 8) && w1197.S0.reg .rdi == some (.load 0 80 8) &&
    w1197.S0.reg .rsp == some (.ptr 0 24) && loadSym w1197.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1197.S0 [(0, 24, 32)] && w1197.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1202_ok : (csOk w1202.S0 && keeps w1202.S0 [.rax, .r10, .r11] &&
    w1202.S0.reg .rcx == some (.load 0 104 8) && w1202.S0.reg .rdx == some (.load 0 88 8) &&
    w1202.S0.reg .rsi == some (.reg .rbp) && w1202.S0.reg .rdi == some (.reg .r13) &&
    w1202.S0.reg .rsp == some (.ptr 0 24) && w1202.S0.reg .r8 == some (.reg .rax) &&
    w1202.S0.reg .r9 == some (.reg .rdx) && loadSym w1202.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1202.S0 [(0, 24, 32)] && w1202.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1209_ok : (keeps w1209.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w1209.S0.reg .rsp == some (.ptr 0 32) && w1209.S0.reg .r12 == some (.reg .r14) &&
    w1209.S0.reg .r13 == some (.bin .add .W64 (.load 0 48 8) (.reg .r13)) &&
    w1209.S0.reg .r15 == some (.bin .add .W64 (.lit 2) (.reg .r15)) && w1209.S0.mem == [] &&
    w1209.S0.regions == [5456] && keeps w1209.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11] &&
    w1209.S1.reg .rax == some (.load 0 240 8) && w1209.S1.reg .rcx == some (.ptr 0 800) &&
    w1209.S1.reg .rdx == some (.ptr 0 336) && w1209.S1.reg .rsi == some (.ptr 0 872) &&
    w1209.S1.reg .rdi == some (.ptr 0 1296) && w1209.S1.reg .rsp == some (.ptr 0 24) &&
    w1209.S1.reg .r12 == some (.ptr 0 336) &&
    w1209.S1.reg .r13 == some (.bin .add .W64 (.load 0 48 8) (.reg .r13)) &&
    w1209.S1.reg .r14 == some (.ptr 0 872) && w1209.S1.reg .r15 == some (.bin .add .W64 (.load 0 184 8) (.lit 1)) &&
    loadSym w1209.S1.mem 0 24 8 == .retAddr && loadSym w1209.S1.mem 0 832 8 == .load 0 232 8 &&
    loadSym w1209.S1.mem 0 824 8 == .load 0 224 8 && loadSym w1209.S1.mem 0 840 8 == .load 0 240 8 &&
    writesWithin w1209.S1 [(0, 24, 32), (0, 824, 848)] && w1209.S1.regions == [5456] &&
    keeps w1209.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w1209.S2.reg .rdi == some (.load 0 832 8) && w1209.S2.reg .rsp == some (.ptr 0 24) &&
    w1209.S2.reg .r12 == some (.reg .r14) && w1209.S2.reg .r13 == some (.bin .add .W64 (.load 0 48 8) (.reg .r13)) &&
    w1209.S2.reg .r15 == some (.load 0 184 8) && loadSym w1209.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1209.S2 [(0, 24, 32)] && w1209.S2.regions == [5456]) = true := by
  decide +kernel

theorem w1220_ok : (keeps w1220.S0 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w1220.S0.reg .rax == some (.load 0 240 8) && w1220.S0.reg .rcx == some (.ptr 0 800) &&
    w1220.S0.reg .rdx == some (.ptr 0 336) && w1220.S0.reg .rsi == some (.ptr 0 872) &&
    w1220.S0.reg .rdi == some (.ptr 0 1296) && w1220.S0.reg .rsp == some (.ptr 0 24) &&
    w1220.S0.reg .r12 == some (.ptr 0 336) && w1220.S0.reg .r14 == some (.ptr 0 872) &&
    w1220.S0.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) && loadSym w1220.S0.mem 0 24 8 == .retAddr &&
    loadSym w1220.S0.mem 0 832 8 == .load 0 232 8 && loadSym w1220.S0.mem 0 824 8 == .load 0 224 8 &&
    loadSym w1220.S0.mem 0 840 8 == .load 0 240 8 && writesWithin w1220.S0 [(0, 24, 32), (0, 824, 848)] &&
    w1220.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1233_ok : (keeps w1233.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w1233.S0.reg .rdi == some (.ptr 0 872) && w1233.S0.reg .rsp == some (.ptr 0 24) &&
    w1233.S0.reg .r12 == some (.ptr 0 336) && w1233.S0.reg .r14 == some (.ptr 0 872) &&
    loadSym w1233.S0.mem 0 24 8 == .retAddr && writesWithin w1233.S0 [(0, 24, 32)] &&
    w1233.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1235_ok : (keeps w1235.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w1235.S0.reg .rax == some (.load 0 1328 8) && w1235.S0.reg .rsp == some (.ptr 0 32) &&
    w1235.S0.reg .r12 == some (.ptr 0 336) && w1235.S0.reg .r14 == some (.ptr 0 872) &&
    loadSym w1235.S0.mem 0 896 8 == .load 0 1320 8 && loadSym w1235.S0.mem 0 888 8 == .load 0 1312 8 &&
    loadSym w1235.S0.mem 0 880 8 == .load 0 1304 8 && loadSym w1235.S0.mem 0 872 8 == .load 0 1296 8 &&
    loadSym w1235.S0.mem 0 904 8 == .load 0 1328 8 && writesWithin w1235.S0 [(0, 872, 912)] &&
    w1235.S0.regions == [5456] && keeps w1235.S1 [.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w1235.S1.reg .rax == some (.load 0 1328 8) && w1235.S1.reg .rdx == some (.lit 192) &&
    w1235.S1.reg .rsi == some (.ptr 0 720) && w1235.S1.reg .rdi == some (.ptr 0 336) &&
    w1235.S1.reg .rsp == some (.ptr 0 24) && w1235.S1.reg .r12 == some (.ptr 0 336) &&
    w1235.S1.reg .r14 == some (.ptr 0 872) && loadSym w1235.S1.mem 0 24 8 == .retAddr &&
    loadSym w1235.S1.mem 0 896 8 == .load 0 1320 8 && loadSym w1235.S1.mem 0 888 8 == .load 0 1312 8 &&
    loadSym w1235.S1.mem 0 880 8 == .load 0 1304 8 && loadSym w1235.S1.mem 0 872 8 == .load 0 1296 8 &&
    loadSym w1235.S1.mem 0 904 8 == .load 0 1328 8 && writesWithin w1235.S1 [(0, 24, 32), (0, 872, 912)] &&
    w1235.S1.regions == [5456]) = true := by
  decide +kernel

theorem w1247_ok : (csOk w1247.S0 && keeps w1247.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w1247.S0.reg .rdi == some (.ptr 0 488) && w1247.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w1247.S0.mem 0 24 8 == .retAddr && writesWithin w1247.S0 [(0, 24, 32)] &&
    w1247.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1249_ok : (csOk w1249.S0 && keeps w1249.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1249.S0.reg .rsp == some (.ptr 0 32) && w1249.S0.mem == [] && w1249.S0.regions == [5456] &&
    keeps w1249.S1 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1249.S1.reg .rax == some (.bin .add .W64 (.load 0 352 8) (.bin .shl .W64 (.load 0 400 8) (.lit 7))) &&
    w1249.S1.reg .rcx == some (.load 0 432 8) && w1249.S1.reg .rsp == some (.ptr 0 32) &&
    w1249.S1.reg .r14 == some (.load 0 400 8) && loadSym w1249.S1.mem 0 56 8 == .load 0 432 8 &&
    writesWithin w1249.S1 [(0, 56, 64)] && w1249.S1.regions == [5456] &&
    keeps w1249.S2 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1249.S2.reg .rax == some (.bin .add .W64 (.load 0 352 8) (.bin .shl .W64 (.load 0 400 8) (.lit 7))) &&
    w1249.S2.reg .rcx == some (.load 0 432 8) && w1249.S2.reg .rsp == some (.ptr 0 32) &&
    w1249.S2.reg .r14 == some (.load 0 400 8) && loadSym w1249.S2.mem 0 56 8 == .load 0 432 8 &&
    writesWithin w1249.S2 [(0, 56, 64)] && w1249.S2.regions == [5456] &&
    keeps w1249.S3 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w1249.S3.reg .rax == some (.bin .add .W64 (.load 0 352 8) (.bin .shl .W64 (.load 0 400 8) (.lit 7))) &&
    w1249.S3.reg .rbx == some (.load 0 512 8) && w1249.S3.reg .rcx == some (.load 0 432 8) &&
    w1249.S3.reg .rsi == some (.load 0 520 8) && w1249.S3.reg .rdi == some (.load 0 504 8) &&
    w1249.S3.reg .rsp == some (.ptr 0 24) && w1249.S3.reg .r14 == some (.load 0 400 8) &&
    w1249.S3.reg .r15 == some (.load 0 504 8) && loadSym w1249.S3.mem 0 24 8 == .retAddr &&
    loadSym w1249.S3.mem 0 56 8 == .load 0 432 8 && writesWithin w1249.S3 [(0, 24, 32), (0, 56, 64)] &&
    w1249.S3.regions == [5456]) = true := by
  decide +kernel

theorem w1266_ok : (csOk w1266.S0 && keeps w1266.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1266.S0.reg .rsp == some (.ptr 0 32) && w1266.S0.mem == [] && w1266.S0.regions == [5456] &&
    keeps w1266.S1 [.rbp, .r8, .r9, .r10, .r11] && w1266.S1.reg .rax == some (.load 0 56 8) &&
w1266.S1.reg .rbx == some (.bin .shr .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 0 408 8)
      (.lit 63))) (.lit 63)) (.lit 6)) && w1266.S1.reg .rcx == some (.lit 8) &&
    w1266.S1.reg .rdx == some (.ptr 0 1296) &&
w1266.S1.reg .rsi == some (.un .trunc .W32 (.label
      "_RINvNvMCs48I2BCgYXOC_15stable_parallelNtB5_4Task3new4callNCINvB5_8for_eachNCINvB5_11map_c\
        ollectANtNtNtCskB3gjX9qNab_17stable_primitives5field8gf2_64x24F128j40_NCNvMs_NtNtCs0YqWd25\
        m9hN_10stable_pcs10stack_open5basisNtB2E_5Terms4lifts_0E0E0EB2I_"
      )) &&
w1266.S1.reg .rdi == some (.bin .shr .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 0 408 8)
      (.lit 63))) (.lit 63)) (.lit 6)) && w1266.S1.reg .rsp == some (.ptr 0 24) &&
w1266.S1.reg .r12 == some (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 0 408 8) (.lit 63))) (.lit
      63)) && w1266.S1.reg .r13 == some (.lit 9223372036854775800) &&
    w1266.S1.reg .r14 == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 0 408 8) (.lit 63))) &&
    w1266.S1.reg .r15 == some (.ptr 0 224) && loadSym w1266.S1.mem 0 24 8 == .retAddr &&
    loadSym w1266.S1.mem 0 1328 8 == .lit 8 && loadSym w1266.S1.mem 0 96 8 == .lit 8 &&
    loadSym w1266.S1.mem 0 1320 8 == .ptr 0 224 && loadSym w1266.S1.mem 0 1312 8 == .load 0 56 8 &&
    loadSym w1266.S1.mem 0 1304 8 == .load 0 424 8 && loadSym w1266.S1.mem 0 1296 8 == .ptr 0 336 &&
    loadSym w1266.S1.mem 0 80 8 == .lit 0 && loadSym w1266.S1.mem 0 240 8 == .lit 0 &&
    loadSym w1266.S1.mem 0 232 8 == .lit 8 && loadSym w1266.S1.mem 0 224 8 == .lit 0 &&
    loadSym w1266.S1.mem 0 672 8 == .lit 0 && loadSym w1266.S1.mem 0 664 8 == .lit 8 &&
    loadSym w1266.S1.mem 0 656 8 == .lit 0 &&
    loadSym w1266.S1.mem 0 88 8 == .ite (.cmp .ult .W64 (.reg .rbx) (.reg .r15)) (.reg .rbx) (.reg .r15) &&
    loadSym w1266.S1.mem 0 48 8 == .load 0 424 8 && loadSym w1266.S1.mem 0 72 8 == .load 0 880 8 &&
    loadSym w1266.S1.mem 0 104 8 == .load 0 872 8 &&
    writesWithin w1266.S1 [(0, 24, 32), (0, 48, 56), (0, 72, 112), (0, 224, 248), (0, 656, 680), (0, 1296, 1336)] &&
    w1266.S1.regions == [5456] && keeps w1266.S2 [.rdx, .rbp, .r8, .r9, .r10, .r11] &&
w1266.S2.reg .rax == some (.bin .merge .W8 (.bin .and .W32 (.load 0 408 8) (.lit 63)) (.ite (.not (.cmp .ult .W64
      (.bin .and .W32 (.load 0 408 8) (.lit 63)) (.lit 60))) (.lit 1) (.lit 0))) &&
w1266.S2.reg .rbx == some (.bin .shr .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 0 408 8)
      (.lit 63))) (.lit 63)) (.lit 6)) && w1266.S2.reg .rsi == some (.lit 8) &&
w1266.S2.reg .rdi == some (.bin .shl .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32
      (.load 0 408 8) (.lit 63))) (.lit 63)) (.lit 6)) (.lit 10)) && w1266.S2.reg .rsp == some (.ptr 0 24) &&
w1266.S2.reg .r12 == some (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 0 408 8) (.lit 63))) (.lit
      63)) && w1266.S2.reg .r13 == some (.lit 9223372036854775800) &&
    w1266.S2.reg .r14 == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 0 408 8) (.lit 63))) &&
    w1266.S2.reg .r15 == some (.ite (.cmp .ult .W64 (.reg .rbx) (.reg .r15)) (.reg .rbx) (.reg .r15)) &&
    loadSym w1266.S2.mem 0 24 8 == .retAddr && loadSym w1266.S2.mem 0 240 8 == .lit 0 &&
    loadSym w1266.S2.mem 0 232 8 == .lit 8 && loadSym w1266.S2.mem 0 224 8 == .lit 0 &&
    loadSym w1266.S2.mem 0 672 8 == .lit 0 && loadSym w1266.S2.mem 0 664 8 == .lit 8 &&
    loadSym w1266.S2.mem 0 656 8 == .lit 0 &&
    loadSym w1266.S2.mem 0 88 8 == .ite (.cmp .ult .W64 (.reg .rbx) (.reg .r15)) (.reg .rbx) (.reg .r15) &&
    loadSym w1266.S2.mem 0 48 8 == .load 0 424 8 && loadSym w1266.S2.mem 0 72 8 == .load 0 880 8 &&
    loadSym w1266.S2.mem 0 104 8 == .load 0 872 8 &&
writesWithin w1266.S2 [(0, 24, 32), (0, 48, 56), (0, 72, 80), (0, 88, 96), (0, 104, 112), (0, 224, 248), (0, 656,
      680)] && w1266.S2.regions == [5456] && keeps w1266.S3 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11] &&
w1266.S3.reg .rax == some (.bin .merge .W8 (.bin .and .W32 (.load 0 408 8) (.lit 63)) (.ite (.not (.cmp .ult .W64
      (.bin .and .W32 (.load 0 408 8) (.lit 63)) (.lit 60))) (.lit 1) (.lit 0))) &&
w1266.S3.reg .rbx == some (.bin .shr .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 0 408 8)
      (.lit 63))) (.lit 63)) (.lit 6)) &&
w1266.S3.reg .rdi == some (.bin .shl .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32
      (.load 0 408 8) (.lit 63))) (.lit 63)) (.lit 6)) (.lit 10)) && w1266.S3.reg .rsp == some (.ptr 0 32) &&
w1266.S3.reg .r12 == some (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 0 408 8) (.lit 63))) (.lit
      63)) && w1266.S3.reg .r13 == some (.lit 9223372036854775800) &&
    w1266.S3.reg .r14 == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 0 408 8) (.lit 63))) &&
    w1266.S3.reg .r15 == some (.ite (.cmp .ult .W64 (.reg .rbx) (.reg .r15)) (.reg .rbx) (.reg .r15)) &&
    loadSym w1266.S3.mem 0 240 8 == .lit 0 && loadSym w1266.S3.mem 0 232 8 == .lit 8 &&
    loadSym w1266.S3.mem 0 224 8 == .lit 0 && loadSym w1266.S3.mem 0 672 8 == .lit 0 &&
    loadSym w1266.S3.mem 0 664 8 == .lit 8 && loadSym w1266.S3.mem 0 656 8 == .lit 0 &&
    loadSym w1266.S3.mem 0 88 8 == .ite (.cmp .ult .W64 (.reg .rbx) (.reg .r15)) (.reg .rbx) (.reg .r15) &&
    loadSym w1266.S3.mem 0 48 8 == .load 0 424 8 && loadSym w1266.S3.mem 0 72 8 == .load 0 880 8 &&
    loadSym w1266.S3.mem 0 104 8 == .load 0 872 8 &&
    writesWithin w1266.S3 [(0, 48, 56), (0, 72, 80), (0, 88, 96), (0, 104, 112), (0, 224, 248), (0, 656, 680)] &&
    w1266.S3.regions == [5456] && keeps w1266.S4 [.rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w1266.S4.reg .rax == some (.load 0 424 8) && w1266.S4.reg .rsi == some (.lit 8) &&
    w1266.S4.reg .rdi == some (.bin .mul .W64 (.reg .r14) (.lit 88)) && w1266.S4.reg .rsp == some (.ptr 0 24) &&
    w1266.S4.reg .r13 == some (.load 0 392 8) &&
    w1266.S4.reg .r15 == some (.ite (.cmp .ult .W64 (.reg .rbx) (.reg .r15)) (.reg .rbx) (.reg .r15)) &&
    loadSym w1266.S4.mem 0 24 8 == .retAddr &&
    loadSym w1266.S4.mem 0 88 8 == .ite (.cmp .ult .W64 (.reg .rbx) (.reg .r15)) (.reg .rbx) (.reg .r15) &&
    loadSym w1266.S4.mem 0 48 8 == .load 0 424 8 && loadSym w1266.S4.mem 0 72 8 == .load 0 880 8 &&
    loadSym w1266.S4.mem 0 104 8 == .load 0 872 8 &&
    writesWithin w1266.S4 [(0, 24, 32), (0, 48, 56), (0, 72, 80), (0, 88, 96), (0, 104, 112)] &&
    w1266.S4.regions == [5456]) = true := by
  decide +kernel

theorem w1283_ok : (csOk w1283.S0 && keeps w1283.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1283.S0.reg .rsp == some (.ptr 0 32) && w1283.S0.mem == [] && w1283.S0.regions == [5456] &&
    keeps w1283.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1283.S1.reg .rsp == some (.ptr 0 32) && w1283.S1.reg .r12 == some (.lit 80) &&
    w1283.S1.reg .r15 == some (.reg .r14) && loadSym w1283.S1.mem 0 40 8 == .reg .rax &&
    loadSym w1283.S1.mem 0 112 8 == .reg .r14 && loadSym w1283.S1.mem 0 672 8 == .lit 0 &&
    loadSym w1283.S1.mem 0 664 8 == .reg .rax && loadSym w1283.S1.mem 0 656 8 == .reg .r14 &&
    writesWithin w1283.S1 [(0, 40, 48), (0, 112, 120), (0, 656, 680)] && w1283.S1.regions == [5456]) = true := by
  decide +kernel

theorem w1292_ok : (csOk w1292.S0 && keeps w1292.S0 [.rax, .rdx, .rdi, .r8, .r9, .r10, .r11] &&
    w1292.S0.reg .rcx == some (.bin .sub .W64 (.load 0 56 8) (.load 1 16 8)) &&
    w1292.S0.reg .rsi == some (.load 1 16 8) && w1292.S0.reg .rsp == some (.ptr 0 32) && w1292.S0.mem == [] &&
    w1292.S0.regions == [5456, 24] && csOk w1292.S1 && keeps w1292.S1 [.rax, .rdx, .rdi, .r8, .r9, .r10, .r11] &&
    w1292.S1.reg .rcx == some (.bin .sub .W64 (.load 0 56 8) (.load 1 16 8)) &&
    w1292.S1.reg .rsi == some (.load 1 16 8) && w1292.S1.reg .rsp == some (.ptr 0 32) && w1292.S1.mem == [] &&
    w1292.S1.regions == [5456, 24] && keeps w1292.S2 [.rax, .rbx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1292.S2.reg .rcx == some (.load 1 0 8) && w1292.S2.reg .rdx == some (.lit 2048) &&
    w1292.S2.reg .rsi == some (.bin .add .W64 (.load 0 48 8) (.bin .shl .W64 (.load 1 16 8) (.lit 4))) &&
    w1292.S2.reg .rdi == some (.ptr 0 1296) &&
    w1292.S2.reg .rbp == some (.ite (.cmp .ult .W64 (.load 1 0 8) (.load 0 408 8)) (.load 1 0 8) (.load 0 408 8)) &&
    w1292.S2.reg .rsp == some (.ptr 0 24) && loadSym w1292.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1292.S2 [(0, 24, 32)] && w1292.S2.regions == [5456, 24]) = true := by
  decide +kernel

theorem w1309_ok : (keeps w1309.S0 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1309.S0.reg .rax == some (.lit 4) && w1309.S0.reg .rbx == some (.reg .r13) &&
    w1309.S0.reg .rsi == some (.load 1 0 8) && w1309.S0.reg .rdi == some (.ptr 0 224) &&
    w1309.S0.reg .rsp == some (.ptr 0 24) && w1309.S0.reg .r13 == some (.load 1 0 8) &&
    loadSym w1309.S0.mem 0 24 8 == .retAddr && writesWithin w1309.S0 [(0, 24, 32)] &&
    w1309.S0.regions == [5456, 32]) = true := by
  decide +kernel

theorem w1322_ok : (keeps w1322.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1322.S0.reg .rdx == some (.bin .sub .W64 (.reg .rbp) (.reg .r14)) &&
    w1322.S0.reg .rsi == some (.bin .add .W64 (.reg .r13) (.bin .shl .W64 (.reg .r14) (.lit 4))) &&
    w1322.S0.reg .rdi == some (.ptr 0 592) && w1322.S0.reg .rsp == some (.ptr 0 24) &&
    w1322.S0.reg .r13 == some (.reg .rbx) &&
    w1322.S0.reg .r14 == some (.bin .add .W64 (.reg .r13) (.bin .shl .W64 (.reg .r14) (.lit 4))) &&
    loadSym w1322.S0.mem 0 24 8 == .retAddr && writesWithin w1322.S0 [(0, 24, 32)] &&
    w1322.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1330_ok : (keeps w1330.S0 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1330.S0.reg .rbx == some (.ptr 0 272) && w1330.S0.reg .rdx == some (.lit 128) &&
    w1330.S0.reg .rsi == some (.ptr 0 1296) && w1330.S0.reg .rdi == some (.ptr 0 272) &&
    w1330.S0.reg .rsp == some (.ptr 0 24) && loadSym w1330.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1330.S0 [(0, 24, 32)] && w1330.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1335_ok : (keeps w1335.S0 [.rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1335.S0.reg .rax == some (.load 0 40 8) && w1335.S0.reg .rbx == some (.ptr 0 272) &&
    w1335.S0.reg .rcx == some (.bin .shl .W64 (.lit 1) (.reg .rbp)) && w1335.S0.reg .rdx == some (.load 0 288 8) &&
    w1335.S0.reg .rsi == some (.load 1 0 8) && w1335.S0.reg .rsp == some (.ptr 0 32) &&
    w1335.S0.reg .r12 == some (.bin .add .W64 (.lit 88) (.reg .r12)) &&
    w1335.S0.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.lit 1)) &&
    loadSym w1335.S0.mem 2 80 8 == .bin .shl .W64 (.lit 1) (.reg .rbp) &&
    loadSym w1335.S0.mem 2 72 8 == .load 1 0 8 && loadSym w1335.S0.mem 2 24 8 == .load 0 592 8 &&
    loadSym w1335.S0.mem 2 16 8 == .load 0 240 8 && loadSym w1335.S0.mem 2 8 8 == .load 0 232 8 &&
    loadSym w1335.S0.mem 2 0 8 == .load 0 224 8 && loadSym w1335.S0.mem 2 56 8 == .load 0 280 8 &&
    loadSym w1335.S0.mem 2 48 8 == .load 0 272 8 && loadSym w1335.S0.mem 2 40 8 == .load 0 608 8 &&
    loadSym w1335.S0.mem 2 32 8 == .load 0 600 8 && loadSym w1335.S0.mem 2 64 8 == .load 0 288 8 &&
    loadSym w1335.S0.mem 0 256 8 == .load 0 600 8 && loadSym w1335.S0.mem 0 248 8 == .load 0 592 8 &&
    loadSym w1335.S0.mem 0 264 8 == .load 0 608 8 && writesWithin w1335.S0 [(0, 248, 272), (2, 0, 88)] &&
    w1335.S0.regions == [5456, 16, 88] && keeps w1335.S1 [.rbp, .r8, .r9, .r10, .r11] &&
    w1335.S1.reg .rax == some (.load 0 56 8) &&
w1335.S1.reg .rbx == some (.bin .shr .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 0 408 8)
      (.lit 63))) (.lit 63)) (.lit 6)) && w1335.S1.reg .rcx == some (.lit 8) &&
    w1335.S1.reg .rdx == some (.ptr 0 1296) &&
w1335.S1.reg .rsi == some (.un .trunc .W32 (.label
      "_RINvNvMCs48I2BCgYXOC_15stable_parallelNtB5_4Task3new4callNCINvB5_8for_eachNCINvB5_11map_c\
        ollectANtNtNtCskB3gjX9qNab_17stable_primitives5field8gf2_64x24F128j40_NCNvMs_NtNtCs0YqWd25\
        m9hN_10stable_pcs10stack_open5basisNtB2E_5Terms4lifts_0E0E0EB2I_"
      )) &&
w1335.S1.reg .rdi == some (.bin .shr .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 0 408 8)
      (.lit 63))) (.lit 63)) (.lit 6)) && w1335.S1.reg .rsp == some (.ptr 0 24) &&
w1335.S1.reg .r12 == some (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 0 408 8) (.lit 63))) (.lit
      63)) && w1335.S1.reg .r13 == some (.lit 9223372036854775800) &&
    w1335.S1.reg .r14 == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 0 408 8) (.lit 63))) &&
    w1335.S1.reg .r15 == some (.ptr 0 224) && loadSym w1335.S1.mem 0 24 8 == .retAddr &&
    loadSym w1335.S1.mem 0 1328 8 == .lit 8 && loadSym w1335.S1.mem 0 96 8 == .lit 8 &&
    loadSym w1335.S1.mem 0 1320 8 == .ptr 0 224 && loadSym w1335.S1.mem 0 1312 8 == .load 0 56 8 &&
    loadSym w1335.S1.mem 0 1304 8 == .load 0 48 8 && loadSym w1335.S1.mem 0 1296 8 == .ptr 0 336 &&
    loadSym w1335.S1.mem 0 80 8 == .lit 0 && loadSym w1335.S1.mem 0 240 8 == .load 0 112 8 &&
    loadSym w1335.S1.mem 0 232 8 == .load 0 664 8 && loadSym w1335.S1.mem 0 224 8 == .load 0 656 8 &&
    loadSym w1335.S1.mem 2 80 8 == .bin .shl .W64 (.lit 1) (.reg .rbp) &&
    loadSym w1335.S1.mem 2 72 8 == .load 1 0 8 && loadSym w1335.S1.mem 2 24 8 == .load 0 592 8 &&
    loadSym w1335.S1.mem 2 16 8 == .load 0 240 8 && loadSym w1335.S1.mem 2 8 8 == .load 0 232 8 &&
    loadSym w1335.S1.mem 2 0 8 == .load 0 224 8 && loadSym w1335.S1.mem 2 56 8 == .load 0 280 8 &&
    loadSym w1335.S1.mem 2 48 8 == .load 0 272 8 && loadSym w1335.S1.mem 2 40 8 == .load 0 608 8 &&
    loadSym w1335.S1.mem 2 32 8 == .load 0 600 8 && loadSym w1335.S1.mem 2 64 8 == .load 0 288 8 &&
    loadSym w1335.S1.mem 0 256 8 == .load 0 600 8 && loadSym w1335.S1.mem 0 248 8 == .load 0 592 8 &&
    loadSym w1335.S1.mem 0 264 8 == .load 0 608 8 &&
    writesWithin w1335.S1 [(0, 24, 32), (0, 80, 88), (0, 96, 104), (0, 224, 272), (0, 1296, 1336), (2, 0, 88)] &&
    w1335.S1.regions == [5456, 16, 88] && keeps w1335.S2 [.rbp, .r8, .r9, .r10, .r11] &&
w1335.S2.reg .rax == some (.bin .merge .W8 (.bin .and .W32 (.load 0 408 8) (.lit 63)) (.ite (.not (.cmp .ult .W64
      (.bin .and .W32 (.load 0 408 8) (.lit 63)) (.lit 60))) (.lit 1) (.lit 0))) &&
w1335.S2.reg .rbx == some (.bin .shr .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 0 408 8)
      (.lit 63))) (.lit 63)) (.lit 6)) && w1335.S2.reg .rdx == some (.load 0 288 8) &&
    w1335.S2.reg .rsi == some (.lit 8) &&
w1335.S2.reg .rdi == some (.bin .shl .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32
      (.load 0 408 8) (.lit 63))) (.lit 63)) (.lit 6)) (.lit 10)) && w1335.S2.reg .rsp == some (.ptr 0 24) &&
w1335.S2.reg .r12 == some (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 0 408 8) (.lit 63))) (.lit
      63)) && w1335.S2.reg .r13 == some (.lit 9223372036854775800) &&
    w1335.S2.reg .r14 == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 0 408 8) (.lit 63))) &&
    w1335.S2.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.lit 1)) && loadSym w1335.S2.mem 0 24 8 == .retAddr &&
    loadSym w1335.S2.mem 0 240 8 == .load 0 112 8 && loadSym w1335.S2.mem 0 232 8 == .load 0 664 8 &&
    loadSym w1335.S2.mem 0 224 8 == .load 0 656 8 &&
    loadSym w1335.S2.mem 2 80 8 == .bin .shl .W64 (.lit 1) (.reg .rbp) &&
    loadSym w1335.S2.mem 2 72 8 == .load 1 0 8 && loadSym w1335.S2.mem 2 24 8 == .load 0 592 8 &&
    loadSym w1335.S2.mem 2 16 8 == .load 0 240 8 && loadSym w1335.S2.mem 2 8 8 == .load 0 232 8 &&
    loadSym w1335.S2.mem 2 0 8 == .load 0 224 8 && loadSym w1335.S2.mem 2 56 8 == .load 0 280 8 &&
    loadSym w1335.S2.mem 2 48 8 == .load 0 272 8 && loadSym w1335.S2.mem 2 40 8 == .load 0 608 8 &&
    loadSym w1335.S2.mem 2 32 8 == .load 0 600 8 && loadSym w1335.S2.mem 2 64 8 == .load 0 288 8 &&
    loadSym w1335.S2.mem 0 256 8 == .load 0 600 8 && loadSym w1335.S2.mem 0 248 8 == .load 0 592 8 &&
    loadSym w1335.S2.mem 0 264 8 == .load 0 608 8 &&
    writesWithin w1335.S2 [(0, 24, 32), (0, 224, 272), (2, 0, 88)] && w1335.S2.regions == [5456, 16, 88] &&
    keeps w1335.S3 [.rbp, .r8, .r9, .r10, .r11] &&
w1335.S3.reg .rax == some (.bin .merge .W8 (.bin .and .W32 (.load 0 408 8) (.lit 63)) (.ite (.not (.cmp .ult .W64
      (.bin .and .W32 (.load 0 408 8) (.lit 63)) (.lit 60))) (.lit 1) (.lit 0))) &&
w1335.S3.reg .rbx == some (.bin .shr .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 0 408 8)
      (.lit 63))) (.lit 63)) (.lit 6)) && w1335.S3.reg .rdx == some (.load 0 288 8) &&
    w1335.S3.reg .rsi == some (.load 1 0 8) &&
w1335.S3.reg .rdi == some (.bin .shl .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32
      (.load 0 408 8) (.lit 63))) (.lit 63)) (.lit 6)) (.lit 10)) && w1335.S3.reg .rsp == some (.ptr 0 32) &&
w1335.S3.reg .r12 == some (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 0 408 8) (.lit 63))) (.lit
      63)) && w1335.S3.reg .r13 == some (.lit 9223372036854775800) &&
    w1335.S3.reg .r14 == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 0 408 8) (.lit 63))) &&
    w1335.S3.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.lit 1)) &&
    loadSym w1335.S3.mem 0 240 8 == .load 0 112 8 && loadSym w1335.S3.mem 0 232 8 == .load 0 664 8 &&
    loadSym w1335.S3.mem 0 224 8 == .load 0 656 8 &&
    loadSym w1335.S3.mem 2 80 8 == .bin .shl .W64 (.lit 1) (.reg .rbp) &&
    loadSym w1335.S3.mem 2 72 8 == .load 1 0 8 && loadSym w1335.S3.mem 2 24 8 == .load 0 592 8 &&
    loadSym w1335.S3.mem 2 16 8 == .load 0 240 8 && loadSym w1335.S3.mem 2 8 8 == .load 0 232 8 &&
    loadSym w1335.S3.mem 2 0 8 == .load 0 224 8 && loadSym w1335.S3.mem 2 56 8 == .load 0 280 8 &&
    loadSym w1335.S3.mem 2 48 8 == .load 0 272 8 && loadSym w1335.S3.mem 2 40 8 == .load 0 608 8 &&
    loadSym w1335.S3.mem 2 32 8 == .load 0 600 8 && loadSym w1335.S3.mem 2 64 8 == .load 0 288 8 &&
    loadSym w1335.S3.mem 0 256 8 == .load 0 600 8 && loadSym w1335.S3.mem 0 248 8 == .load 0 592 8 &&
    loadSym w1335.S3.mem 0 264 8 == .load 0 608 8 && writesWithin w1335.S3 [(0, 224, 272), (2, 0, 88)] &&
    w1335.S3.regions == [5456, 16, 88]) = true := by
  decide +kernel

theorem w1392_ok : (csOk w1392.S0 && keeps w1392.S0 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1392.S0.reg .rcx == some (.reg .rax) && w1392.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w1392.S0.mem 0 80 8 == .reg .rbx && writesWithin w1392.S0 [(0, 80, 88)] && w1392.S0.regions == [5456] &&
    keeps w1392.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1392.S1.reg .rax == some (.load 0 56 8) && w1392.S1.reg .rcx == some (.reg .rax) &&
    w1392.S1.reg .rdx == some (.ptr 0 1296) &&
w1392.S1.reg .rsi == some (.un .trunc .W32 (.label
      "_RINvNvMCs48I2BCgYXOC_15stable_parallelNtB5_4Task3new4callNCINvB5_8for_eachNCINvB5_11map_c\
        ollectANtNtNtCskB3gjX9qNab_17stable_primitives5field8gf2_64x24F128j40_NCNvMs_NtNtCs0YqWd25\
        m9hN_10stable_pcs10stack_open5basisNtB2E_5Terms4lifts_0E0E0EB2I_"
      )) && w1392.S1.reg .rdi == some (.reg .rbx) && w1392.S1.reg .rsp == some (.ptr 0 24) &&
    w1392.S1.reg .r15 == some (.ptr 0 224) && loadSym w1392.S1.mem 0 24 8 == .retAddr &&
    loadSym w1392.S1.mem 0 1328 8 == .reg .rax && loadSym w1392.S1.mem 0 96 8 == .reg .rax &&
    loadSym w1392.S1.mem 0 1320 8 == .ptr 0 224 && loadSym w1392.S1.mem 0 1312 8 == .load 0 56 8 &&
    loadSym w1392.S1.mem 0 1304 8 == .load 0 48 8 && loadSym w1392.S1.mem 0 1296 8 == .ptr 0 336 &&
    loadSym w1392.S1.mem 0 80 8 == .reg .rbx &&
    writesWithin w1392.S1 [(0, 24, 32), (0, 80, 88), (0, 96, 104), (0, 1296, 1336)] &&
    w1392.S1.regions == [5456]) = true := by
  decide +kernel

end

end X86.Pilot.StackOpenWalksW6
