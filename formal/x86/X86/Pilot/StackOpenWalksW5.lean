module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym

/-!
# `stack_open::open`: the walks from directives 886 to 1146

From `scripts/walkgen.py Stack_open_open` (its draft's walks starting in this range, the cuts of the whole function).
Region 0 is the stack, 5456 bytes up to the return address's end (the body's RSP, `B m`, at 32), each walk's decided
check (`wI_ok`) its leaves' registers, writes and regions.
-/

namespace X86.Pilot.StackOpenWalksW5

open X86.Sym X86.Code.F.Stack_open_open

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w886` from directive 886, `movq %r13, %rax`. -/
def S886 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w898` from directive 898, `.LStack_open_open_85:`. -/
def S898 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w916` from directive 916, `cmpq $0, 792(%rsp)`. -/
def S916 : SState := (init [5456] [(.r12, .ptr 0 336), (.r14, .ptr 0 872), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w920` from directive 920, `.LStack_open_open_113:`. -/
def S920 : SState := (init [5456] [(.r12, .ptr 0 336), (.r14, .ptr 0 872), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w939` from directive 939, `cmpq $0, 816(%rsp)`. -/
def S939 : SState := (init [5456] [(.r12, .ptr 0 336), (.r14, .ptr 0 872), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w944` from directive 944, `.LStack_open_open_115:`. -/
def S944 : SState := (init [5456] [(.r12, .ptr 0 336), (.r14, .ptr 0 872), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w972` from directive 972, `.LStack_open_open_118:`. -/
def S972 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w982` from directive 982, `movq %rax, 40(%rsp)`. -/
def S982 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w989` from directive 989, `movq %rax, 56(%rsp)`. -/
def S989 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w996` from directive 996, `movq %rax, 24(%rsp)`. -/
def S996 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1005` from directive 1005, `movq %rax, %r15`. -/
def S1005 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1012` from directive 1012, `movq %rax, %rbp`. -/
def S1012 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1022` from directive 1022, `movq %rax, 56(%rsp)`. -/
def S1022 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1031` from directive 1031, `movq %rax, 96(%rsp)`. -/
def S1031 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1038` from directive 1038, `movq %rax, %r13`. -/
def S1038 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1049` from directive 1049, `movq %rax, 8(%rsp)`. -/
def S1049 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1056` from directive 1056, `leaq 1360(%rsp), %rcx`. -/
def S1056 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1095` from directive 1095, `movq %rbx, %rdi`. -/
def S1095 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1098` from directive 1098, `movq %rbx, %rdi`. -/
def S1098 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1100` from directive 1100, `movq %rax, %r13`. -/
def S1100 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1104` from directive 1104, `movq %r13, 304(%rsp)`. -/
def S1104 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1118` from directive 1118, `movq %rax, %rbx`. -/
def S1118 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1129` from directive 1129, `cmpq $0, 768(%rsp)`. -/
def S1129 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1133` from directive 1133, `.LStack_open_open_123:`. -/
def S1133 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1146` from directive 1146, `testq %rbp, %rbp`. -/
def S1146 : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4

sym_walk w886 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 886 S886
sym_walk w898 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 898 S898
sym_walk w916 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 916 S916
sym_walk w920 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 920 S920
sym_walk w939 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 939 S939
sym_walk w944 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 944 S944
sym_walk w972 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 972 S972
sym_walk w982 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 982 S982
sym_walk w989 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 989 S989
sym_walk w996 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 996 S996
sym_walk w1005 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1005 S1005
sym_walk w1012 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1012 S1012
sym_walk w1022 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1022 S1022
sym_walk w1031 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1031 S1031
sym_walk w1038 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1038 S1038
sym_walk w1049 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1049 S1049
sym_walk w1056 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1056 S1056
sym_walk w1095 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1095 S1095
sym_walk w1098 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1098 S1098
sym_walk w1100 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1100 S1100
sym_walk w1104 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1104 S1104
sym_walk w1118 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1118 S1118
sym_walk w1129 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1129 S1129
sym_walk w1133 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1133 S1133
sym_walk w1146 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 1146 S1146

theorem w886_ok : (keeps w886.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w886.S0.reg .rax == some (.reg .r13) && w886.S0.reg .rcx == some (.reg .rbx) &&
    w886.S0.reg .rsp == some (.ptr 0 32) && w886.S0.reg .r12 == some (.bin .add .W64 (.reg .rbp) (.reg .r12)) &&
    w886.S0.reg .r15 == some (.bin .add .W64 (.reg .rbx) (.reg .r15)) && w886.S0.mem == [] &&
    w886.S0.regions == [5456] && keeps w886.S1 [.r8, .r9, .r10, .r11, .r14] &&
    w886.S1.reg .rax == some (.reg .r13) && w886.S1.reg .rbx == some (.load 0 136 8) &&
    w886.S1.reg .rcx == some (.reg .rbx) && w886.S1.reg .rdx == some (.lit 4) &&
    w886.S1.reg .rsi == some (.ptr 0 1296) && w886.S1.reg .rdi == some (.load 0 136 8) &&
    w886.S1.reg .rbp == some (.load 0 120 8) && w886.S1.reg .rsp == some (.ptr 0 24) &&
    w886.S1.reg .r12 == some (.bin .add .W64 (.reg .rbp) (.reg .r12)) && w886.S1.reg .r13 == some (.load 0 152 8) &&
    w886.S1.reg .r15 == some (.bin .add .W64 (.reg .rbx) (.reg .r15)) && loadSym w886.S1.mem 0 24 8 == .retAddr &&
    loadSym w886.S1.mem 0 1320 8 == .lit 0 && loadSym w886.S1.mem 0 1312 8 == .lit 0 &&
    loadSym w886.S1.mem 0 1304 8 == .lit 0 && loadSym w886.S1.mem 0 1296 8 == .lit 0 &&
    loadSym w886.S1.mem 0 1352 8 == .lit 0 && loadSym w886.S1.mem 0 1344 8 == .lit 0 &&
    loadSym w886.S1.mem 0 1336 8 == .lit 0 && loadSym w886.S1.mem 0 1328 8 == .lit 0 &&
    loadSym w886.S1.mem 0 360 8 == .lit 0 && loadSym w886.S1.mem 0 352 8 == .lit 0 &&
    loadSym w886.S1.mem 0 344 8 == .lit 0 && loadSym w886.S1.mem 0 336 8 == .lit 0 &&
    loadSym w886.S1.mem 0 392 8 == .lit 0 && loadSym w886.S1.mem 0 384 8 == .lit 0 &&
    loadSym w886.S1.mem 0 376 8 == .lit 0 && loadSym w886.S1.mem 0 368 8 == .lit 0 &&
    writesWithin w886.S1 [(0, 24, 32), (0, 336, 400), (0, 1296, 1360)] && w886.S1.regions == [5456] &&
    keeps w886.S2 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r14] && w886.S2.reg .rax == some (.load 0 816 8) &&
    w886.S2.reg .rbx == some (.lit 0) && w886.S2.reg .rcx == some (.reg .rbx) &&
    w886.S2.reg .rbp == some (.load 0 120 8) && w886.S2.reg .rsp == some (.ptr 0 32) &&
    w886.S2.reg .r12 == some (.bin .add .W64 (.reg .rbp) (.reg .r12)) &&
w886.S2.reg .r13 == some (.bin .add .W64 (.load 0 152 8) (.ite (.cmp .ult .W64 (.load 0 152 8) (.lit 1)) (.lit 1)
      (.lit 0))) && w886.S2.reg .r15 == some (.bin .add .W64 (.reg .rbx) (.reg .r15)) &&
loadSym w886.S2.mem 0 152 8 == .bin .add .W64 (.load 0 152 8) (.ite (.cmp .ult .W64 (.load 0 152 8) (.lit 1)) (.lit 1)
      (.lit 0)) && loadSym w886.S2.mem 0 200 8 == .load 0 816 8 && loadSym w886.S2.mem 0 168 8 == .load 0 808 8 &&
    loadSym w886.S2.mem 0 144 8 == .load 0 864 8 && loadSym w886.S2.mem 0 208 8 == .load 0 856 8 &&
    loadSym w886.S2.mem 0 216 8 == .load 0 840 8 && loadSym w886.S2.mem 0 160 8 == .load 0 832 8 &&
    loadSym w886.S2.mem 0 360 8 == .lit 0 && loadSym w886.S2.mem 0 352 8 == .lit 0 &&
    loadSym w886.S2.mem 0 344 8 == .lit 0 && loadSym w886.S2.mem 0 336 8 == .lit 0 &&
    loadSym w886.S2.mem 0 392 8 == .lit 0 && loadSym w886.S2.mem 0 384 8 == .lit 0 &&
    loadSym w886.S2.mem 0 376 8 == .lit 0 && loadSym w886.S2.mem 0 368 8 == .lit 0 &&
    writesWithin w886.S2 [(0, 144, 176), (0, 200, 224), (0, 336, 400)] && w886.S2.regions == [5456] &&
    keeps w886.S3 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r14] && w886.S3.reg .rax == some (.reg .r13) &&
    w886.S3.reg .rcx == some (.reg .rbx) && w886.S3.reg .rdi == some (.load 0 48 8) &&
    w886.S3.reg .rbp == some (.load 0 120 8) && w886.S3.reg .rsp == some (.ptr 0 24) &&
    w886.S3.reg .r12 == some (.bin .add .W64 (.reg .rbp) (.reg .r12)) &&
    w886.S3.reg .r15 == some (.bin .add .W64 (.reg .rbx) (.reg .r15)) && loadSym w886.S3.mem 0 24 8 == .retAddr &&
    writesWithin w886.S3 [(0, 24, 32)] && w886.S3.regions == [5456]) = true := by
  decide +kernel

theorem w898_ok : (keeps w898.S0 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w898.S0.reg .rbx == some (.load 0 136 8) && w898.S0.reg .rdx == some (.lit 4) &&
    w898.S0.reg .rsi == some (.ptr 0 1296) && w898.S0.reg .rdi == some (.load 0 136 8) &&
    w898.S0.reg .rsp == some (.ptr 0 24) && w898.S0.reg .r13 == some (.load 0 152 8) &&
    loadSym w898.S0.mem 0 24 8 == .retAddr && loadSym w898.S0.mem 0 1320 8 == .lit 0 &&
    loadSym w898.S0.mem 0 1312 8 == .lit 0 && loadSym w898.S0.mem 0 1304 8 == .lit 0 &&
    loadSym w898.S0.mem 0 1296 8 == .lit 0 && loadSym w898.S0.mem 0 1352 8 == .lit 0 &&
    loadSym w898.S0.mem 0 1344 8 == .lit 0 && loadSym w898.S0.mem 0 1336 8 == .lit 0 &&
    loadSym w898.S0.mem 0 1328 8 == .lit 0 && loadSym w898.S0.mem 0 360 8 == .lit 0 &&
    loadSym w898.S0.mem 0 352 8 == .lit 0 && loadSym w898.S0.mem 0 344 8 == .lit 0 &&
    loadSym w898.S0.mem 0 336 8 == .lit 0 && loadSym w898.S0.mem 0 392 8 == .lit 0 &&
    loadSym w898.S0.mem 0 384 8 == .lit 0 && loadSym w898.S0.mem 0 376 8 == .lit 0 &&
    loadSym w898.S0.mem 0 368 8 == .lit 0 && writesWithin w898.S0 [(0, 24, 32), (0, 336, 400), (0, 1296, 1360)] &&
    w898.S0.regions == [5456] &&
    keeps w898.S1 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w898.S1.reg .rax == some (.load 0 816 8) && w898.S1.reg .rbx == some (.lit 0) &&
    w898.S1.reg .rsp == some (.ptr 0 32) &&
w898.S1.reg .r13 == some (.bin .add .W64 (.load 0 152 8) (.ite (.cmp .ult .W64 (.load 0 152 8) (.lit 1)) (.lit 1)
      (.lit 0))) &&
loadSym w898.S1.mem 0 152 8 == .bin .add .W64 (.load 0 152 8) (.ite (.cmp .ult .W64 (.load 0 152 8) (.lit 1)) (.lit 1)
      (.lit 0)) && loadSym w898.S1.mem 0 200 8 == .load 0 816 8 && loadSym w898.S1.mem 0 168 8 == .load 0 808 8 &&
    loadSym w898.S1.mem 0 144 8 == .load 0 864 8 && loadSym w898.S1.mem 0 208 8 == .load 0 856 8 &&
    loadSym w898.S1.mem 0 216 8 == .load 0 840 8 && loadSym w898.S1.mem 0 160 8 == .load 0 832 8 &&
    loadSym w898.S1.mem 0 360 8 == .lit 0 && loadSym w898.S1.mem 0 352 8 == .lit 0 &&
    loadSym w898.S1.mem 0 344 8 == .lit 0 && loadSym w898.S1.mem 0 336 8 == .lit 0 &&
    loadSym w898.S1.mem 0 392 8 == .lit 0 && loadSym w898.S1.mem 0 384 8 == .lit 0 &&
    loadSym w898.S1.mem 0 376 8 == .lit 0 && loadSym w898.S1.mem 0 368 8 == .lit 0 &&
    writesWithin w898.S1 [(0, 144, 176), (0, 200, 224), (0, 336, 400)] && w898.S1.regions == [5456]) = true := by
  decide +kernel

theorem w916_ok : (keeps w916.S0 [.rbx, .rbp, .r9, .r10, .r11, .r13, .r15] &&
    w916.S0.reg .rax == some (.load 0 888 8) && w916.S0.reg .rcx == some (.lit 1) &&
    w916.S0.reg .rdx == some (.reg .r13) && w916.S0.reg .rsi == some (.ptr 0 720) &&
    w916.S0.reg .rdi == some (.ptr 0 336) && w916.S0.reg .rsp == some (.ptr 0 24) &&
    w916.S0.reg .r8 == some (.ptr 0 1296) && w916.S0.reg .r12 == some (.ptr 0 336) &&
    w916.S0.reg .r14 == some (.ptr 0 872) && loadSym w916.S0.mem 0 24 8 == .retAddr &&
    loadSym w916.S0.mem 0 1296 8 == .lit 1 && loadSym w916.S0.mem 0 1304 8 == .load 0 904 8 &&
    loadSym w916.S0.mem 0 1320 8 == .load 0 896 8 && loadSym w916.S0.mem 0 1312 8 == .load 0 888 8 &&
    loadSym w916.S0.mem 0 840 8 == .load 0 352 8 && loadSym w916.S0.mem 0 832 8 == .load 0 344 8 &&
    loadSym w916.S0.mem 0 824 8 == .load 0 336 8 &&
    writesWithin w916.S0 [(0, 24, 32), (0, 824, 848), (0, 1296, 1328)] && w916.S0.regions == [5456] &&
    keeps w916.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w916.S1.reg .rdi == some (.load 0 832 8) && w916.S1.reg .rsp == some (.ptr 0 24) &&
    w916.S1.reg .r12 == some (.ptr 0 336) && w916.S1.reg .r14 == some (.ptr 0 872) &&
    loadSym w916.S1.mem 0 24 8 == .retAddr && writesWithin w916.S1 [(0, 24, 32)] &&
    w916.S1.regions == [5456]) = true := by
  decide +kernel

theorem w920_ok : (keeps w920.S0 [.rbx, .rbp, .r9, .r10, .r11, .r13, .r15] &&
    w920.S0.reg .rax == some (.load 0 888 8) && w920.S0.reg .rcx == some (.lit 1) &&
    w920.S0.reg .rdx == some (.reg .r13) && w920.S0.reg .rsi == some (.ptr 0 720) &&
    w920.S0.reg .rdi == some (.ptr 0 336) && w920.S0.reg .rsp == some (.ptr 0 24) &&
    w920.S0.reg .r8 == some (.ptr 0 1296) && w920.S0.reg .r12 == some (.ptr 0 336) &&
    w920.S0.reg .r14 == some (.ptr 0 872) && loadSym w920.S0.mem 0 24 8 == .retAddr &&
    loadSym w920.S0.mem 0 1296 8 == .lit 1 && loadSym w920.S0.mem 0 1304 8 == .load 0 904 8 &&
    loadSym w920.S0.mem 0 1320 8 == .load 0 896 8 && loadSym w920.S0.mem 0 1312 8 == .load 0 888 8 &&
    loadSym w920.S0.mem 0 840 8 == .load 0 352 8 && loadSym w920.S0.mem 0 832 8 == .load 0 344 8 &&
    loadSym w920.S0.mem 0 824 8 == .load 0 336 8 &&
    writesWithin w920.S0 [(0, 24, 32), (0, 824, 848), (0, 1296, 1328)] && w920.S0.regions == [5456]) = true := by
  decide +kernel

theorem w939_ok : (keeps w939.S0 [.rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w939.S0.reg .rax == some (.load 0 352 8) && w939.S0.reg .rbx == some (.load 0 136 8) &&
    w939.S0.reg .rcx == some (.ptr 0 800) && w939.S0.reg .rdx == some (.lit 4) &&
    w939.S0.reg .rsi == some (.ptr 0 1296) && w939.S0.reg .rdi == some (.load 0 136 8) &&
    w939.S0.reg .rsp == some (.ptr 0 24) && w939.S0.reg .r12 == some (.ptr 0 336) &&
    w939.S0.reg .r14 == some (.ptr 0 872) && loadSym w939.S0.mem 0 24 8 == .retAddr &&
    loadSym w939.S0.mem 0 1320 8 == .lit 0 && loadSym w939.S0.mem 0 1312 8 == .lit 0 &&
    loadSym w939.S0.mem 0 1304 8 == .lit 0 && loadSym w939.S0.mem 0 1296 8 == .lit 0 &&
    loadSym w939.S0.mem 0 1352 8 == .lit 0 && loadSym w939.S0.mem 0 1344 8 == .lit 0 &&
    loadSym w939.S0.mem 0 1336 8 == .lit 0 && loadSym w939.S0.mem 0 1328 8 == .lit 0 &&
    loadSym w939.S0.mem 0 360 8 == .lit 0 && loadSym w939.S0.mem 0 352 8 == .lit 0 &&
    loadSym w939.S0.mem 0 344 8 == .lit 0 && loadSym w939.S0.mem 0 336 8 == .lit 0 &&
    loadSym w939.S0.mem 0 392 8 == .lit 0 && loadSym w939.S0.mem 0 384 8 == .lit 0 &&
    loadSym w939.S0.mem 0 376 8 == .lit 0 && loadSym w939.S0.mem 0 368 8 == .lit 0 &&
    loadSym w939.S0.mem 0 856 8 == .load 0 344 8 && loadSym w939.S0.mem 0 848 8 == .load 0 336 8 &&
    loadSym w939.S0.mem 0 864 8 == .load 0 352 8 &&
    writesWithin w939.S0 [(0, 24, 32), (0, 336, 400), (0, 848, 872), (0, 1296, 1360)] && w939.S0.regions == [5456] &&
    keeps w939.S1 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r15] && w939.S1.reg .rax == some (.load 0 816 8) &&
    w939.S1.reg .rbx == some (.lit 0) && w939.S1.reg .rcx == some (.ptr 0 800) &&
    w939.S1.reg .rsp == some (.ptr 0 32) && w939.S1.reg .r12 == some (.ptr 0 336) &&
w939.S1.reg .r13 == some (.bin .add .W64 (.reg .r13) (.ite (.cmp .ult .W64 (.reg .r13) (.lit 1)) (.lit 1) (.lit 0)))
      && w939.S1.reg .r14 == some (.ptr 0 872) &&
loadSym w939.S1.mem 0 152 8 == .bin .add .W64 (.reg .r13) (.ite (.cmp .ult .W64 (.reg .r13) (.lit 1)) (.lit 1) (.lit
      0)) && loadSym w939.S1.mem 0 200 8 == .load 0 816 8 && loadSym w939.S1.mem 0 168 8 == .load 0 808 8 &&
    loadSym w939.S1.mem 0 144 8 == .load 0 352 8 && loadSym w939.S1.mem 0 208 8 == .load 0 344 8 &&
    loadSym w939.S1.mem 0 216 8 == .load 0 840 8 && loadSym w939.S1.mem 0 160 8 == .load 0 832 8 &&
    loadSym w939.S1.mem 0 360 8 == .lit 0 && loadSym w939.S1.mem 0 352 8 == .lit 0 &&
    loadSym w939.S1.mem 0 344 8 == .lit 0 && loadSym w939.S1.mem 0 336 8 == .lit 0 &&
    loadSym w939.S1.mem 0 392 8 == .lit 0 && loadSym w939.S1.mem 0 384 8 == .lit 0 &&
    loadSym w939.S1.mem 0 376 8 == .lit 0 && loadSym w939.S1.mem 0 368 8 == .lit 0 &&
    loadSym w939.S1.mem 0 856 8 == .load 0 344 8 && loadSym w939.S1.mem 0 848 8 == .load 0 336 8 &&
    loadSym w939.S1.mem 0 864 8 == .load 0 352 8 &&
    writesWithin w939.S1 [(0, 144, 176), (0, 200, 224), (0, 336, 400), (0, 848, 872)] && w939.S1.regions == [5456] &&
    keeps w939.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w939.S2.reg .rbx == some (.load 0 40 8) && w939.S2.reg .rdi == some (.load 0 856 8) &&
    w939.S2.reg .rsp == some (.ptr 0 24) && w939.S2.reg .r12 == some (.ptr 0 336) &&
    w939.S2.reg .r14 == some (.ptr 0 872) && loadSym w939.S2.mem 0 24 8 == .retAddr &&
    writesWithin w939.S2 [(0, 24, 32)] && w939.S2.regions == [5456]) = true := by
  decide +kernel

theorem w944_ok : (keeps w944.S0 [.rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w944.S0.reg .rax == some (.load 0 352 8) && w944.S0.reg .rbx == some (.load 0 136 8) &&
    w944.S0.reg .rcx == some (.ptr 0 800) && w944.S0.reg .rdx == some (.lit 4) &&
    w944.S0.reg .rsi == some (.ptr 0 1296) && w944.S0.reg .rdi == some (.load 0 136 8) &&
    w944.S0.reg .rsp == some (.ptr 0 24) && w944.S0.reg .r12 == some (.ptr 0 336) &&
    w944.S0.reg .r14 == some (.ptr 0 872) && loadSym w944.S0.mem 0 24 8 == .retAddr &&
    loadSym w944.S0.mem 0 1320 8 == .lit 0 && loadSym w944.S0.mem 0 1312 8 == .lit 0 &&
    loadSym w944.S0.mem 0 1304 8 == .lit 0 && loadSym w944.S0.mem 0 1296 8 == .lit 0 &&
    loadSym w944.S0.mem 0 1352 8 == .lit 0 && loadSym w944.S0.mem 0 1344 8 == .lit 0 &&
    loadSym w944.S0.mem 0 1336 8 == .lit 0 && loadSym w944.S0.mem 0 1328 8 == .lit 0 &&
    loadSym w944.S0.mem 0 360 8 == .lit 0 && loadSym w944.S0.mem 0 352 8 == .lit 0 &&
    loadSym w944.S0.mem 0 344 8 == .lit 0 && loadSym w944.S0.mem 0 336 8 == .lit 0 &&
    loadSym w944.S0.mem 0 392 8 == .lit 0 && loadSym w944.S0.mem 0 384 8 == .lit 0 &&
    loadSym w944.S0.mem 0 376 8 == .lit 0 && loadSym w944.S0.mem 0 368 8 == .lit 0 &&
    loadSym w944.S0.mem 0 856 8 == .load 0 344 8 && loadSym w944.S0.mem 0 848 8 == .load 0 336 8 &&
    loadSym w944.S0.mem 0 864 8 == .load 0 352 8 &&
    writesWithin w944.S0 [(0, 24, 32), (0, 336, 400), (0, 848, 872), (0, 1296, 1360)] && w944.S0.regions == [5456] &&
    keeps w944.S1 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r15] && w944.S1.reg .rax == some (.load 0 816 8) &&
    w944.S1.reg .rbx == some (.lit 0) && w944.S1.reg .rcx == some (.ptr 0 800) &&
    w944.S1.reg .rsp == some (.ptr 0 32) && w944.S1.reg .r12 == some (.ptr 0 336) &&
w944.S1.reg .r13 == some (.bin .add .W64 (.reg .r13) (.ite (.cmp .ult .W64 (.reg .r13) (.lit 1)) (.lit 1) (.lit 0)))
      && w944.S1.reg .r14 == some (.ptr 0 872) &&
loadSym w944.S1.mem 0 152 8 == .bin .add .W64 (.reg .r13) (.ite (.cmp .ult .W64 (.reg .r13) (.lit 1)) (.lit 1) (.lit
      0)) && loadSym w944.S1.mem 0 200 8 == .load 0 816 8 && loadSym w944.S1.mem 0 168 8 == .load 0 808 8 &&
    loadSym w944.S1.mem 0 144 8 == .load 0 352 8 && loadSym w944.S1.mem 0 208 8 == .load 0 344 8 &&
    loadSym w944.S1.mem 0 216 8 == .load 0 840 8 && loadSym w944.S1.mem 0 160 8 == .load 0 832 8 &&
    loadSym w944.S1.mem 0 360 8 == .lit 0 && loadSym w944.S1.mem 0 352 8 == .lit 0 &&
    loadSym w944.S1.mem 0 344 8 == .lit 0 && loadSym w944.S1.mem 0 336 8 == .lit 0 &&
    loadSym w944.S1.mem 0 392 8 == .lit 0 && loadSym w944.S1.mem 0 384 8 == .lit 0 &&
    loadSym w944.S1.mem 0 376 8 == .lit 0 && loadSym w944.S1.mem 0 368 8 == .lit 0 &&
    loadSym w944.S1.mem 0 856 8 == .load 0 344 8 && loadSym w944.S1.mem 0 848 8 == .load 0 336 8 &&
    loadSym w944.S1.mem 0 864 8 == .load 0 352 8 &&
    writesWithin w944.S1 [(0, 144, 176), (0, 200, 224), (0, 336, 400), (0, 848, 872)] &&
    w944.S1.regions == [5456]) = true := by
  decide +kernel

theorem w972_ok : (keeps w972.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w972.S0.reg .rcx == some (.bin .add .W64 (.reg .rbx) (.reg .rbx)) && w972.S0.reg .rdx == some (.reg .rbp) &&
    w972.S0.reg .rsi == some (.load 0 216 8) && w972.S0.reg .rdi == some (.load 0 160 8) &&
    w972.S0.reg .rsp == some (.ptr 0 24) && w972.S0.reg .r13 == some (.load 0 216 8) &&
    w972.S0.reg .r14 == some (.bin .add .W64 (.reg .rbx) (.reg .rbx)) && w972.S0.reg .r15 == some (.load 0 160 8) &&
    loadSym w972.S0.mem 0 24 8 == .retAddr && writesWithin w972.S0 [(0, 24, 32)] &&
    w972.S0.regions == [5456]) = true := by
  decide +kernel

theorem w982_ok : (csOk w982.S0 && keeps w982.S0 [.rax, .r8, .r9, .r10, .r11] &&
    w982.S0.reg .rcx == some (.bin .add .W64 (.bin .mul .W64 (.reg .rbx) (.lit 2)) (.lit 1)) &&
    w982.S0.reg .rdx == some (.reg .rbp) && w982.S0.reg .rsi == some (.reg .r13) &&
    w982.S0.reg .rdi == some (.reg .r15) && w982.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w982.S0.mem 0 24 8 == .retAddr && loadSym w982.S0.mem 0 112 8 == .reg .rdx &&
    loadSym w982.S0.mem 0 72 8 == .reg .rax && writesWithin w982.S0 [(0, 24, 32), (0, 72, 80), (0, 112, 120)] &&
    w982.S0.regions == [5456]) = true := by
  decide +kernel

theorem w989_ok : (csOk w989.S0 && keeps w989.S0 [.rax, .r8, .r9, .r10, .r11] &&
    w989.S0.reg .rcx == some (.reg .rbx) && w989.S0.reg .rdx == some (.reg .rbp) &&
    w989.S0.reg .rsi == some (.load 0 144 8) && w989.S0.reg .rdi == some (.load 0 208 8) &&
    w989.S0.reg .rsp == some (.ptr 0 24) && loadSym w989.S0.mem 0 24 8 == .retAddr &&
    loadSym w989.S0.mem 0 104 8 == .reg .rdx && loadSym w989.S0.mem 0 88 8 == .reg .rax &&
    writesWithin w989.S0 [(0, 24, 32), (0, 88, 96), (0, 104, 112)] && w989.S0.regions == [5456]) = true := by
  decide +kernel

theorem w996_ok : (keeps w996.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w996.S0.reg .rcx == some (.reg .r14) && w996.S0.reg .rdx == some (.reg .rbp) &&
    w996.S0.reg .rsi == some (.load 0 200 8) && w996.S0.reg .rdi == some (.load 0 168 8) &&
    w996.S0.reg .rsp == some (.ptr 0 24) && w996.S0.reg .r12 == some (.load 0 200 8) &&
    w996.S0.reg .r13 == some (.load 0 168 8) && loadSym w996.S0.mem 0 24 8 == .retAddr &&
    loadSym w996.S0.mem 0 48 8 == .reg .rdx && loadSym w996.S0.mem 0 56 8 == .reg .rax &&
    writesWithin w996.S0 [(0, 24, 32), (0, 48, 64)] && w996.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1005_ok : (keeps w1005.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1005.S0.reg .rcx == some (.bin .add .W64 (.bin .mul .W64 (.reg .rbx) (.lit 2)) (.lit 1)) &&
    w1005.S0.reg .rdx == some (.reg .rbp) && w1005.S0.reg .rsi == some (.reg .r12) &&
    w1005.S0.reg .rdi == some (.reg .r13) && w1005.S0.reg .rsp == some (.ptr 0 24) &&
    w1005.S0.reg .r15 == some (.reg .rax) && loadSym w1005.S0.mem 0 24 8 == .retAddr &&
    loadSym w1005.S0.mem 0 40 8 == .reg .rdx && writesWithin w1005.S0 [(0, 24, 32), (0, 40, 48)] &&
    w1005.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1012_ok : (keeps w1012.S0 [.rax, .rbx, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w1012.S0.reg .rcx == some (.load 0 104 8) && w1012.S0.reg .rdx == some (.load 0 88 8) &&
    w1012.S0.reg .rsi == some (.load 0 40 8) && w1012.S0.reg .rdi == some (.reg .r15) &&
    w1012.S0.reg .rbp == some (.reg .rax) && w1012.S0.reg .rsp == some (.ptr 0 24) &&
    w1012.S0.reg .r12 == some (.load 0 40 8) && w1012.S0.reg .r14 == some (.reg .rdx) &&
    loadSym w1012.S0.mem 0 24 8 == .retAddr && loadSym w1012.S0.mem 0 96 8 == .reg .rdx &&
    loadSym w1012.S0.mem 0 80 8 == .reg .rax && writesWithin w1012.S0 [(0, 24, 32), (0, 80, 88), (0, 96, 104)] &&
    w1012.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1022_ok : (keeps w1022.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w1022.S0.reg .rcx == some (.load 0 112 8) && w1022.S0.reg .rdx == some (.load 0 72 8) &&
    w1022.S0.reg .rsi == some (.reg .r12) && w1022.S0.reg .rdi == some (.reg .r15) &&
    w1022.S0.reg .rsp == some (.ptr 0 24) && w1022.S0.reg .r12 == some (.load 0 72 8) &&
    w1022.S0.reg .r13 == some (.load 0 112 8) && loadSym w1022.S0.mem 0 24 8 == .retAddr &&
    loadSym w1022.S0.mem 0 104 8 == .reg .rdx && loadSym w1022.S0.mem 0 88 8 == .reg .rax &&
    writesWithin w1022.S0 [(0, 24, 32), (0, 88, 96), (0, 104, 112)] && w1022.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1031_ok : (csOk w1031.S0 && keeps w1031.S0 [.rax, .r8, .r9, .r10, .r11] &&
    w1031.S0.reg .rcx == some (.reg .r13) && w1031.S0.reg .rdx == some (.reg .r12) &&
    w1031.S0.reg .rsi == some (.reg .r14) && w1031.S0.reg .rdi == some (.reg .rbp) &&
    w1031.S0.reg .rsp == some (.ptr 0 24) && loadSym w1031.S0.mem 0 24 8 == .retAddr &&
    loadSym w1031.S0.mem 0 176 8 == .reg .rdx && loadSym w1031.S0.mem 0 128 8 == .reg .rax &&
    writesWithin w1031.S0 [(0, 24, 32), (0, 128, 136), (0, 176, 184)] && w1031.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1038_ok : (keeps w1038.S0 [.rax, .rbx, .r8, .r9, .r10, .r11, .r15] &&
    w1038.S0.reg .rcx == some (.load 0 48 8) && w1038.S0.reg .rdx == some (.load 0 56 8) &&
    w1038.S0.reg .rsi == some (.load 0 40 8) && w1038.S0.reg .rdi == some (.reg .r15) &&
    w1038.S0.reg .rbp == some (.load 0 56 8) && w1038.S0.reg .rsp == some (.ptr 0 24) &&
    w1038.S0.reg .r12 == some (.bin .xor .W64 (.reg .rdx) (.load 0 176 8)) &&
    w1038.S0.reg .r13 == some (.bin .xor .W64 (.reg .rax) (.load 0 128 8)) &&
    w1038.S0.reg .r14 == some (.load 0 48 8) && loadSym w1038.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1038.S0 [(0, 24, 32)] && w1038.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1049_ok : (keeps w1049.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1049.S0.reg .rcx == some (.reg .r14) && w1049.S0.reg .rdx == some (.reg .rbp) &&
    w1049.S0.reg .rsi == some (.load 0 96 8) && w1049.S0.reg .rdi == some (.load 0 80 8) &&
    w1049.S0.reg .rsp == some (.ptr 0 24) && w1049.S0.reg .r15 == some (.reg .rdx) &&
    loadSym w1049.S0.mem 0 24 8 == .retAddr && loadSym w1049.S0.mem 0 40 8 == .reg .rax &&
    writesWithin w1049.S0 [(0, 24, 32), (0, 40, 48)] && w1049.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1056_ok : (keeps w1056.S0 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1056.S0.reg .rax == some (.lit 64) && w1056.S0.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w1056.S0.reg .rcx == some (.reg .rdx) && w1056.S0.reg .rbp == some (.load 0 120 8) &&
    w1056.S0.reg .rsp == some (.ptr 0 32) && w1056.S0.reg .r13 == some (.load 0 152 8) &&
    loadSym w1056.S0.mem 0 392 8 == .bin .xor .W64 (.load 0 392 8) (.reg .rdx) &&
    loadSym w1056.S0.mem 0 384 8 == .bin .xor .W64 (.load 0 384 8) (.reg .rax) &&
    loadSym w1056.S0.mem 0 376 8 == .bin .xor .W64 (.load 0 376 8) (.reg .r15) &&
    loadSym w1056.S0.mem 0 368 8 == .bin .xor .W64 (.load 0 368 8) (.load 0 40 8) &&
    loadSym w1056.S0.mem 0 360 8 == .bin .xor .W64 (.load 0 360 8) (.reg .r12) &&
    loadSym w1056.S0.mem 0 352 8 == .bin .xor .W64 (.load 0 352 8) (.reg .r13) &&
    loadSym w1056.S0.mem 0 344 8 == .bin .xor .W64 (.load 0 344 8) (.load 0 104 8) &&
    loadSym w1056.S0.mem 0 336 8 == .bin .xor .W64 (.load 0 336 8) (.load 0 88 8) &&
    loadSym w1056.S0.mem 0 1384 8 == .reg .rdx && loadSym w1056.S0.mem 0 1376 8 == .reg .rax &&
    loadSym w1056.S0.mem 0 1368 8 == .reg .r15 && loadSym w1056.S0.mem 0 1360 8 == .load 0 40 8 &&
    loadSym w1056.S0.mem 0 1352 8 == .reg .r12 && loadSym w1056.S0.mem 0 1344 8 == .reg .r13 &&
    loadSym w1056.S0.mem 0 1336 8 == .load 0 104 8 && loadSym w1056.S0.mem 0 1328 8 == .load 0 88 8 &&
    loadSym w1056.S0.mem 0 1400 8 == .lit 0 && loadSym w1056.S0.mem 0 1392 8 == .lit 0 &&
    writesWithin w1056.S0 [(0, 336, 400), (0, 1328, 1408)] && w1056.S0.regions == [5456] &&
    keeps w1056.S1 [.r8, .r9, .r10, .r11, .r12, .r14, .r15] && w1056.S1.reg .rax == some (.lit 64) &&
    w1056.S1.reg .rbx == some (.load 0 136 8) && w1056.S1.reg .rcx == some (.reg .rdx) &&
    w1056.S1.reg .rdx == some (.lit 4) && w1056.S1.reg .rsi == some (.ptr 0 1296) &&
    w1056.S1.reg .rdi == some (.load 0 136 8) && w1056.S1.reg .rbp == some (.load 0 120 8) &&
    w1056.S1.reg .rsp == some (.ptr 0 24) && w1056.S1.reg .r13 == some (.load 0 152 8) &&
    loadSym w1056.S1.mem 0 24 8 == .retAddr &&
    loadSym w1056.S1.mem 0 1320 8 == .bin .xor .W64 (.load 0 360 8) (.reg .r12) &&
    loadSym w1056.S1.mem 0 1312 8 == .bin .xor .W64 (.load 0 352 8) (.reg .r13) &&
    loadSym w1056.S1.mem 0 1304 8 == .bin .xor .W64 (.load 0 344 8) (.load 0 104 8) &&
    loadSym w1056.S1.mem 0 1296 8 == .bin .xor .W64 (.load 0 336 8) (.load 0 88 8) &&
    loadSym w1056.S1.mem 0 1352 8 == .bin .xor .W64 (.load 0 392 8) (.reg .rdx) &&
    loadSym w1056.S1.mem 0 1344 8 == .bin .xor .W64 (.load 0 384 8) (.reg .rax) &&
    loadSym w1056.S1.mem 0 1336 8 == .bin .xor .W64 (.load 0 376 8) (.reg .r15) &&
    loadSym w1056.S1.mem 0 1328 8 == .bin .xor .W64 (.load 0 368 8) (.load 0 40 8) &&
    loadSym w1056.S1.mem 0 392 8 == .bin .xor .W64 (.load 0 392 8) (.reg .rdx) &&
    loadSym w1056.S1.mem 0 384 8 == .bin .xor .W64 (.load 0 384 8) (.reg .rax) &&
    loadSym w1056.S1.mem 0 376 8 == .bin .xor .W64 (.load 0 376 8) (.reg .r15) &&
    loadSym w1056.S1.mem 0 368 8 == .bin .xor .W64 (.load 0 368 8) (.load 0 40 8) &&
    loadSym w1056.S1.mem 0 360 8 == .bin .xor .W64 (.load 0 360 8) (.reg .r12) &&
    loadSym w1056.S1.mem 0 352 8 == .bin .xor .W64 (.load 0 352 8) (.reg .r13) &&
    loadSym w1056.S1.mem 0 344 8 == .bin .xor .W64 (.load 0 344 8) (.load 0 104 8) &&
    loadSym w1056.S1.mem 0 336 8 == .bin .xor .W64 (.load 0 336 8) (.load 0 88 8) &&
    loadSym w1056.S1.mem 0 1384 8 == .reg .rdx && loadSym w1056.S1.mem 0 1376 8 == .reg .rax &&
    loadSym w1056.S1.mem 0 1368 8 == .reg .r15 && loadSym w1056.S1.mem 0 1360 8 == .load 0 40 8 &&
    loadSym w1056.S1.mem 0 1400 8 == .lit 0 && loadSym w1056.S1.mem 0 1392 8 == .lit 0 &&
    writesWithin w1056.S1 [(0, 24, 32), (0, 336, 400), (0, 1296, 1408)] && w1056.S1.regions == [5456]) = true := by
  decide +kernel

theorem w1095_ok : (csOk w1095.S0 && keeps w1095.S0 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11] &&
    w1095.S0.reg .rsi == some (.lit 7) && w1095.S0.reg .rdi == some (.reg .rbx) &&
    w1095.S0.reg .rsp == some (.ptr 0 24) && loadSym w1095.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1095.S0 [(0, 24, 32)] && w1095.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1098_ok : (csOk w1098.S0 && keeps w1098.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w1098.S0.reg .rdi == some (.reg .rbx) && w1098.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w1098.S0.mem 0 24 8 == .retAddr && writesWithin w1098.S0 [(0, 24, 32)] &&
    w1098.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1100_ok : (keeps w1100.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w1100.S0.reg .rdi == some (.reg .rbx) && w1100.S0.reg .rsp == some (.ptr 0 24) &&
    w1100.S0.reg .r12 == some (.reg .rdx) && w1100.S0.reg .r13 == some (.reg .rax) &&
    loadSym w1100.S0.mem 0 24 8 == .retAddr && writesWithin w1100.S0 [(0, 24, 32)] &&
    w1100.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1104_ok : (keeps w1104.S0 [.rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1104.S0.reg .rax == some (.load 0 736 8) && w1104.S0.reg .rdi == some (.ptr 0 872) &&
    w1104.S0.reg .rbp == some (.bin .add .W64 (.load 0 736 8) (.bin .shl .W64 (.load 0 784 8) (.lit 7))) &&
    w1104.S0.reg .rsp == some (.ptr 0 24) && w1104.S0.reg .r15 == some (.load 0 784 8) &&
    loadSym w1104.S0.mem 0 24 8 == .retAddr && loadSym w1104.S0.mem 0 48 8 == .load 0 736 8 &&
    loadSym w1104.S0.mem 0 360 8 == .reg .rdx && loadSym w1104.S0.mem 0 104 8 == .reg .rdx &&
    loadSym w1104.S0.mem 0 352 8 == .reg .rax && loadSym w1104.S0.mem 0 88 8 == .reg .rax &&
    loadSym w1104.S0.mem 0 344 8 == .reg .r12 && loadSym w1104.S0.mem 0 336 8 == .reg .r13 &&
    writesWithin w1104.S0 [(0, 24, 32), (0, 48, 56), (0, 88, 96), (0, 104, 112), (0, 336, 368)] &&
    w1104.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1118_ok : (keeps w1118.S0 [.rax, .rbp, .r10, .r11, .r12, .r13, .r15] &&
    w1118.S0.reg .rbx == some (.reg .rax) && w1118.S0.reg .rcx == some (.reg .rbp) &&
    w1118.S0.reg .rdx == some (.load 0 816 8) && w1118.S0.reg .rsi == some (.load 0 808 8) &&
    w1118.S0.reg .rdi == some (.ptr 0 1296) && w1118.S0.reg .rsp == some (.ptr 0 24) &&
    w1118.S0.reg .r8 == some (.reg .r13) && w1118.S0.reg .r9 == some (.reg .r12) &&
    w1118.S0.reg .r14 == some (.load 0 808 8) && loadSym w1118.S0.mem 0 24 8 == .retAddr &&
    loadSym w1118.S0.mem 0 112 8 == .reg .r12 && loadSym w1118.S0.mem 0 72 8 == .reg .r13 &&
    writesWithin w1118.S0 [(0, 24, 32), (0, 72, 80), (0, 112, 120)] && w1118.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1129_ok : (keeps w1129.S0 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1129.S0.reg .rax == some (.load 0 1312 8) &&
w1129.S0.reg .rbx == some (.bin .mul .W64 (.bin .sub .W64 (.reg .rbx) (.bin .shr .W64 (.reg .rbx) (.lit 1))) (.reg
      .rbp)) && w1129.S0.reg .rcx == some (.ptr 0 800) &&
w1129.S0.reg .rsi == some (.bin .mul .W64 (.bin .sub .W64 (.reg .rbx) (.bin .shr .W64 (.reg .rbx) (.lit 1))) (.reg
      .rbp)) && w1129.S0.reg .rdi == some (.ptr 0 224) && w1129.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w1129.S0.mem 0 24 8 == .retAddr && loadSym w1129.S0.mem 0 808 8 == .load 0 1304 8 &&
    loadSym w1129.S0.mem 0 800 8 == .load 0 1296 8 && loadSym w1129.S0.mem 0 816 8 == .load 0 1312 8 &&
    writesWithin w1129.S0 [(0, 24, 32), (0, 800, 824)] && w1129.S0.regions == [5456] && csOk w1129.S1 &&
    keeps w1129.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1129.S1.reg .rdi == some (.reg .r14) &&
    w1129.S1.reg .rsp == some (.ptr 0 24) && loadSym w1129.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1129.S1 [(0, 24, 32)] && w1129.S1.regions == [5456]) = true := by
  decide +kernel

theorem w1133_ok : (keeps w1133.S0 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1133.S0.reg .rax == some (.load 0 1312 8) &&
w1133.S0.reg .rbx == some (.bin .mul .W64 (.bin .sub .W64 (.reg .rbx) (.bin .shr .W64 (.reg .rbx) (.lit 1))) (.reg
      .rbp)) && w1133.S0.reg .rcx == some (.ptr 0 800) &&
w1133.S0.reg .rsi == some (.bin .mul .W64 (.bin .sub .W64 (.reg .rbx) (.bin .shr .W64 (.reg .rbx) (.lit 1))) (.reg
      .rbp)) && w1133.S0.reg .rdi == some (.ptr 0 224) && w1133.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w1133.S0.mem 0 24 8 == .retAddr && loadSym w1133.S0.mem 0 808 8 == .load 0 1304 8 &&
    loadSym w1133.S0.mem 0 800 8 == .load 0 1296 8 && loadSym w1133.S0.mem 0 816 8 == .load 0 1312 8 &&
    writesWithin w1133.S0 [(0, 24, 32), (0, 800, 824)] && w1133.S0.regions == [5456]) = true := by
  decide +kernel

theorem w1146_ok : (csOk w1146.S0 && keeps w1146.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1146.S0.reg .rsp == some (.ptr 0 32) && w1146.S0.mem == [] && w1146.S0.regions == [5456] &&
    keeps w1146.S1 [.rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1146.S1.reg .rax == some (.load 0 240 8) && w1146.S1.reg .rbx == some (.load 0 240 8) &&
    w1146.S1.reg .rdx == some (.lit 0) && w1146.S1.reg .rsp == some (.ptr 0 32) && w1146.S1.mem == [] &&
    w1146.S1.regions == [5456]) = true := by
  decide +kernel

end

end X86.Pilot.StackOpenWalksW5
