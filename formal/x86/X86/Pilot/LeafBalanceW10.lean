module

public import X86.Spec.Kit
public import X86.Code.F.Leaf_prove_balance
public meta import X86.Code.F.Leaf_prove_balance
public meta import X86.Sym

/-!
# `prove_balance`: walks `w1419`, `w1429`, `w1441`, `w1451`, `w1453`, `w1476`, `w1488`, `w1503`, `w1525`, `w1554`,
`w1559`, `w1565`

Walk `wI` starts at directive `I` of `Leaf_prove_balance`; the cuts are the loop heads, the frame's restores
and a join (`scripts/walkgen.py`). Region 0 is the frame (aligned to 32 bytes, its base 32 below RSP), or the
pushes and the return address in the entry and exit walks; further regions are the aliases each walk needs.
Each `wI_ok` decides the walk's leaves: registers, writes, regions.
-/

namespace X86.Pilot.LeafBalanceW10

open X86.Sym X86.Code.F.Leaf_prove_balance

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w1419` from directive 1419, `addq $48, %rbx`; regions 1 at `.bin .add .W64 (.lit 1728) (.bin .add .W64
(.ptr 0 32) (.bin .mul .W64 (.reg .r15) (.lit 8)))`. -/
def S1419 : SState := ((init [2400, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.lit 1728)
    (.bin .add .W64 (.ptr 0 32) (.bin .mul .W64 (.reg .r15) (.lit 8)))) 1 0
/-- Walk `w1429` from directive 1429, `.LLeaf_prove_balance_99:`. -/
def S1429 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1441` from directive 1441, `.LLeaf_prove_balance_184:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.reg
.rax)`. -/
def S1441 : SState := ((init [2400, 2152] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.ptr 0 32)
    (.reg .rax)) 1 0
/-- Walk `w1451` from directive 1451, `.LLeaf_prove_balance_186:`. -/
def S1451 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1453` from directive 1453, `.LLeaf_prove_balance_187:`; regions 1 at `.load 0 400 8`, 2 at `.reg .rax`. -/
def S1453 : SState := (((init [2400, 16, 72] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.load 0 400 8) 1
    0).withAlias (.reg .rax) 2 0
/-- Walk `w1476` from directive 1476, `.LLeaf_prove_balance_198:`; regions 1 at `.reg .r13`, 2 at `.reg .rdi` -16,
3 at `.bin .add .W64 (.reg .r12) (.bin .shl .W64 (.reg .rdx) (.lit 4))`, 4 at `.bin .add .W64 (.load 0 176 8)
(.bin .shl .W64 (.load 1 8 8) (.lit 4))`, 5 at `.bin .add .W64 (.load 0 440 8) (.bin .shl .W64 (.load 0 448 8)
(.lit 4))`. -/
def S1476 : SState := ((((((init [2400, 16, 24, 16, 16, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r13)
    1 0).withAlias (.reg .rdi) 2 16).withAlias (.bin .add .W64 (.reg .r12) (.bin .shl .W64 (.reg .rdx) (.lit 4))) 3
    0).withAlias (.bin .add .W64 (.load 0 176 8) (.bin .shl .W64 (.load 1 8 8) (.lit 4))) 4 0).withAlias (.bin .add
    .W64 (.load 0 440 8) (.bin .shl .W64 (.load 0 448 8) (.lit 4))) 5 0
/-- Walk `w1488` from directive 1488, `.LLeaf_prove_balance_202:`; regions 1 at `.bin .add .W64 (.reg .r12) (.reg
.rax)`, 2 at `.bin .add .W64 (.reg .r12) (.reg .r15)`, 3 at `.reg .rdi` -16, 4 at `.bin .add .W64 (.load 0 176
8) (.bin .shl .W64 (.reg .r14) (.lit 4))`, 5 at `.bin .add .W64 (.load 0 440 8) (.bin .shl .W64 (.load 0 448
8) (.lit 4))`. -/
def S1488 : SState := ((((((init [2400, 16, 16, 24, 16, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add
    .W64 (.reg .r12) (.reg .rax)) 1 0).withAlias (.bin .add .W64 (.reg .r12) (.reg .r15)) 2 0).withAlias (.reg .rdi) 3
    16).withAlias (.bin .add .W64 (.load 0 176 8) (.bin .shl .W64 (.reg .r14) (.lit 4))) 4 0).withAlias (.bin .add
    .W64 (.load 0 440 8) (.bin .shl .W64 (.load 0 448 8) (.lit 4))) 5 0
/-- Walk `w1503` from directive 1503, `movq 8(%rsp), %rsi`; regions 1 at `.bin .add .W64 (.load 0 1448 8) (.reg
.r15)`, 2 at `.bin .add .W64 (.load 0 176 8) (.bin .shl .W64 (.reg .r14) (.lit 4))`, 3 at `.bin .add .W64
(.load 0 440 8) (.bin .shl .W64 (.load 0 448 8) (.lit 4))`, 4 at `.load 0 56 8` -16. -/
def S1503 : SState := (((((init [2400, 16, 16, 16, 24] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64
    (.load 0 1448 8) (.reg .r15)) 1 0).withAlias (.bin .add .W64 (.load 0 176 8) (.bin .shl .W64 (.reg .r14) (.lit
    4))) 2 0).withAlias (.bin .add .W64 (.load 0 440 8) (.bin .shl .W64 (.load 0 448 8) (.lit 4))) 3 0).withAlias
    (.load 0 56 8) 4 16
/-- Walk `w1525` from directive 1525, `movq 112(%rsp), %r8`; regions 1 at `.bin .add .W64 (.load 0 440 8) (.bin
.shl .W64 (.load 0 144 8) (.lit 4))`, 2 at `.load 0 56 8` -16. -/
def S1525 : SState := (((init [2400, 16, 24] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.load 0
    440 8) (.bin .shl .W64 (.load 0 144 8) (.lit 4))) 1 0).withAlias (.load 0 56 8) 2 16
/-- Walk `w1554` from directive 1554, `movq 680(%rsp), %r15`. -/
def S1554 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1559` from directive 1559, `cmpq $0, 672(%rsp)`. -/
def S1559 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1565` from directive 1565, `.LLeaf_prove_balance_194:`. -/
def S1565 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5

sym_walk w1419 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1419 S1419
sym_walk w1429 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1429 S1429
sym_walk w1441 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1441 S1441
sym_walk w1451 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1451 S1451
sym_walk w1453 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1453 S1453
sym_walk w1476 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1476 S1476
sym_walk w1488 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1488 S1488
sym_walk w1503 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1503 S1503
sym_walk w1525 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1525 S1525
sym_walk w1554 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1554 S1554
sym_walk w1559 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1559 S1559
sym_walk w1565 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1565 S1565

theorem w1419_ok : (keeps w1419.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w1419.S0.reg .rbx == some (.bin .add .W64 (.lit 48) (.reg .rbx)) && w1419.S0.reg .rsp == some (.ptr 0 32) &&
    w1419.S0.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.lit 1)) && w1419.S0.mem == [] &&
    w1419.S0.regions == [2400, 16] &&
    keeps w1419.S1 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w1419.S1.reg .rax == some (.bin .add .W64 (.lit 1728) (.bin .add .W64 (.ptr 0 32) (.bin .mul .W64 (.reg .r15) (.lit
      8)))) && w1419.S1.reg .rbx == some (.bin .add .W64 (.lit 48) (.reg .rbx)) &&
    w1419.S1.reg .rsp == some (.ptr 0 32) && w1419.S1.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.lit 1)) &&
    w1419.S1.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w1419.S1.mem == [] &&
    w1419.S1.regions == [2400, 16] && keeps w1419.S2 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w1419.S2.reg .rax == some (.lit 0) && w1419.S2.reg .rbx == some (.bin .add .W64 (.lit 48) (.reg .rbx)) &&
    w1419.S2.reg .rcx == some (.ptr 0 1440) && w1419.S2.reg .rdx == some (.lit 0) &&
    w1419.S2.reg .rsp == some (.ptr 0 32) && w1419.S2.reg .r12 == some (.lit 8) &&
    w1419.S2.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && loadSym w1419.S2.mem 0 1456 8 == .lit 0 &&
    loadSym w1419.S2.mem 0 1448 8 == .lit 8 && loadSym w1419.S2.mem 0 1440 8 == .lit 0 &&
    writesWithin w1419.S2 [(0, 1440, 1464)] && w1419.S2.regions == [2400, 16] &&
    keeps w1419.S3 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w1419.S3.reg .rax == some (.bin .add .W64 (.lit 1728) (.bin .add .W64 (.ptr 0 32) (.bin .mul .W64 (.reg .r15) (.lit
      8)))) && w1419.S3.reg .rbx == some (.bin .add .W64 (.lit 48) (.reg .rbx)) &&
    w1419.S3.reg .rdi == some (.load 1 8 8) && w1419.S3.reg .rsp == some (.ptr 0 24) &&
    w1419.S3.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.lit 1)) && loadSym w1419.S3.mem 0 24 8 == .retAddr &&
    writesWithin w1419.S3 [(0, 24, 32)] && w1419.S3.regions == [2400, 16]) = true := by
  decide +kernel

theorem w1429_ok : (
    keeps w1429.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1429.S0.reg .rsp == some (.ptr 0 32) && w1429.S0.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    w1429.S0.mem == [] && w1429.S0.regions == [2400] &&
    keeps w1429.S1 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w1429.S1.reg .rax == some (.lit 0) && w1429.S1.reg .rcx == some (.ptr 0 1440) &&
    w1429.S1.reg .rdx == some (.lit 0) && w1429.S1.reg .rsp == some (.ptr 0 32) &&
    w1429.S1.reg .r12 == some (.lit 8) && w1429.S1.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    loadSym w1429.S1.mem 0 1456 8 == .lit 0 && loadSym w1429.S1.mem 0 1448 8 == .lit 8 &&
    loadSym w1429.S1.mem 0 1440 8 == .lit 0 && writesWithin w1429.S1 [(0, 1440, 1464)] &&
    w1429.S1.regions == [2400]) = true := by
  decide +kernel

theorem w1441_ok : (csOk w1441.S0 && keeps w1441.S0 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1441.S0.reg .rcx == some (.load 0 64 8) && w1441.S0.reg .rsp == some (.ptr 0 32) && w1441.S0.mem == [] &&
    w1441.S0.regions == [2400, 2152] &&
    keeps w1441.S1 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1441.S1.reg .rax == some (.load 1 2144 8) && w1441.S1.reg .rcx == some (.load 1 2136 8) &&
    w1441.S1.reg .rsp == some (.ptr 0 32) &&
    w1441.S1.reg .r13 == some (.bin .add .W64 (.load 1 2136 8) (.bin .shl .W64 (.bin .add .W64 (.load 1 2144 8) (.bin
      .mul
      .W64 (.load 1 2144 8) (.lit 4))) (.lit 4))) &&
    w1441.S1.reg .r14 == some (.bin .add .W64 (.reg .rax) (.lit 88)) && w1441.S1.mem == [] &&
    w1441.S1.regions == [2400, 2152]) = true := by
  decide +kernel

theorem w1451_ok : (csOk w1451.S0 && keeps w1451.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1451.S0.reg .rax == some (.reg .rcx) && w1451.S0.reg .rsp == some (.ptr 0 32) && w1451.S0.mem == [] &&
    w1451.S0.regions == [2400]) = true := by
  decide +kernel

theorem w1453_ok : (csOk w1453.S0 && keeps w1453.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1453.S0.reg .rax == some (.reg .r14) && w1453.S0.reg .rsp == some (.ptr 0 32) && w1453.S0.mem == [] &&
    w1453.S0.regions == [2400, 16, 72] && csOk w1453.S1 && keeps w1453.S1 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1453.S1.reg .rax == some (.load 1 8 8) && w1453.S1.reg .rcx == some (.un .popcnt .W64 (.load 1 8 8)) &&
    w1453.S1.reg .rsp == some (.ptr 0 32) && w1453.S1.mem == [] && w1453.S1.regions == [2400, 16, 72] &&
    csOk w1453.S2 && keeps w1453.S2 [.rsi, .rdi, .r8, .r9, .r10, .r11] && w1453.S2.reg .rax == some (.load 1 8 8) &&
    w1453.S2.reg .rcx == some (.un .popcnt .W64 (.load 1 8 8)) &&
    w1453.S2.reg .rdx == some (.un .tzcnt .W64 (.load 1 8 8)) && w1453.S2.reg .rsp == some (.ptr 0 32) &&
    w1453.S2.mem == [] && w1453.S2.regions == [2400, 16, 72] && keeps w1453.S3 [.rbp, .r9, .r10, .r11, .r13, .r14] &&
    w1453.S3.reg .rax == some (.load 1 8 8) && w1453.S3.reg .rbx == some (.load 0 2160 8) &&
    w1453.S3.reg .rcx == some (.load 0 400 8) && w1453.S3.reg .rdx == some (.un .tzcnt .W64 (.load 1 8 8)) &&
    w1453.S3.reg .rsi == some (.load 0 48 8) && w1453.S3.reg .rdi == some (.ptr 0 1248) &&
    w1453.S3.reg .rsp == some (.ptr 0 24) && w1453.S3.reg .r8 == some (.lit 16) &&
    w1453.S3.reg .r12 == some (.ptr 0 1248) && w1453.S3.reg .r15 == some (.load 0 2152 8) &&
    loadSym w1453.S3.mem 0 24 8 == .retAddr && writesWithin w1453.S3 [(0, 24, 32)] &&
    w1453.S3.regions == [2400, 16, 72] && csOk w1453.S4 && keeps w1453.S4 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w1453.S4.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 80)) &&
    w1453.S4.reg .rdi == some (.bin .add .W64 (.reg .rax) (.lit 80)) && w1453.S4.reg .rsp == some (.ptr 0 32) &&
    w1453.S4.mem == [] && w1453.S4.regions == [2400, 16, 72] &&
    keeps w1453.S5 [.rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w1453.S5.reg .rax == some (.lit 0) &&
    w1453.S5.reg .rbx == some (.reg .rdx) && w1453.S5.reg .rcx == some (.lit 8) &&
    w1453.S5.reg .rdx == some (.load 2 64 8) && w1453.S5.reg .rsi == some (.load 2 32 8) &&
    w1453.S5.reg .rdi == some (.bin .add .W64 (.reg .rax) (.lit 80)) && w1453.S5.reg .rsp == some (.ptr 0 32) &&
    w1453.S5.reg .r8 == some (.lit 0) && loadSym w1453.S5.mem 0 56 8 == .bin .add .W64 (.reg .rax) (.lit 80) &&
    loadSym w1453.S5.mem 0 448 8 == .lit 0 && loadSym w1453.S5.mem 0 440 8 == .lit 8 &&
    loadSym w1453.S5.mem 0 432 8 == .lit 0 && loadSym w1453.S5.mem 0 88 8 == .reg .r14 &&
    loadSym w1453.S5.mem 0 72 8 == .reg .r13 &&
    writesWithin w1453.S5 [(0, 56, 64), (0, 72, 80), (0, 88, 96), (0, 432, 456)] &&
    w1453.S5.regions == [2400, 16, 72] && keeps w1453.S6 [.rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1453.S6.reg .rax == some (.lit 0) && w1453.S6.reg .rbx == some (.reg .rdx) &&
    w1453.S6.reg .rcx == some (.lit 8) && w1453.S6.reg .rdx == some (.load 2 64 8) &&
    w1453.S6.reg .rsi == some (.load 0 48 8) && w1453.S6.reg .rdi == some (.ptr 0 704) &&
    w1453.S6.reg .rsp == some (.ptr 0 24) && w1453.S6.reg .r8 == some (.lit 0) &&
    loadSym w1453.S6.mem 0 24 8 == .retAddr && loadSym w1453.S6.mem 0 40 8 == .lit 8 &&
    loadSym w1453.S6.mem 0 56 8 == .bin .add .W64 (.reg .rax) (.lit 80) && loadSym w1453.S6.mem 0 448 8 == .lit 0 &&
    loadSym w1453.S6.mem 0 440 8 == .lit 8 && loadSym w1453.S6.mem 0 432 8 == .lit 0 &&
    loadSym w1453.S6.mem 0 88 8 == .reg .r14 && loadSym w1453.S6.mem 0 72 8 == .reg .r13 &&
    writesWithin w1453.S6 [(0, 24, 32), (0, 40, 48), (0, 56, 64), (0, 72, 80), (0, 88, 96), (0, 432, 456)] &&
    w1453.S6.regions == [2400, 16, 72] && keeps w1453.S7 [.rbx, .rdx, .rbp, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1453.S7.reg .rax == some (.lit 0) && w1453.S7.reg .rcx == some (.lit 8) &&
    w1453.S7.reg .rsi == some (.bin .add .W64 (.load 2 24 8) (.bin .shl .W64 (.load 2 32 8) (.lit 5))) &&
    w1453.S7.reg .rdi == some (.bin .add .W64 (.reg .rax) (.lit 80)) && w1453.S7.reg .rsp == some (.ptr 0 32) &&
    w1453.S7.reg .r8 == some (.lit 0) && w1453.S7.reg .r13 == some (.load 2 24 8) &&
    loadSym w1453.S7.mem 0 40 8 == .bin .add .W64 (.load 2 24 8) (.bin .shl .W64 (.load 2 32 8) (.lit 5)) &&
    loadSym w1453.S7.mem 0 56 8 == .bin .add .W64 (.reg .rax) (.lit 80) && loadSym w1453.S7.mem 0 448 8 == .lit 0 &&
    loadSym w1453.S7.mem 0 440 8 == .lit 8 && loadSym w1453.S7.mem 0 432 8 == .lit 0 &&
    loadSym w1453.S7.mem 0 88 8 == .reg .r14 && loadSym w1453.S7.mem 0 72 8 == .reg .r13 &&
    writesWithin w1453.S7 [(0, 40, 48), (0, 56, 64), (0, 72, 80), (0, 88, 96), (0, 432, 456)] &&
    w1453.S7.regions == [2400, 16, 72]) = true := by
  decide +kernel

theorem w1476_ok : (keeps w1476.S0 [.rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1476.S0.reg .rax == some (.bin .sub .W32 (.load 1 0 4) (.lit 1)) && w1476.S0.reg .rbx == some (.reg .rdx) &&
    w1476.S0.reg .rdx == some (.load 2 0 8) && w1476.S0.reg .rsp == some (.ptr 0 32) &&
    w1476.S0.reg .r13 == some (.bin .add .W64 (.lit 32) (.reg .r13)) && w1476.S0.mem == [] &&
    w1476.S0.regions == [2400, 16, 24, 16, 16, 16] &&
    keeps w1476.S1 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1476.S1.reg .rax == some (.bin .sub .W32 (.load 1 0 4) (.lit 1)) && w1476.S1.reg .rbx == some (.reg .rdx) &&
    w1476.S1.reg .rdx == some (.load 2 0 8) && w1476.S1.reg .rsi == some (.load 0 48 8) &&
    w1476.S1.reg .rdi == some (.ptr 0 704) && w1476.S1.reg .rsp == some (.ptr 0 24) &&
    w1476.S1.reg .r13 == some (.bin .add .W64 (.lit 32) (.reg .r13)) && loadSym w1476.S1.mem 0 24 8 == .retAddr &&
    loadSym w1476.S1.mem 0 40 8 == .reg .rcx && writesWithin w1476.S1 [(0, 24, 32), (0, 40, 48)] &&
    w1476.S1.regions == [2400, 16, 24, 16, 16, 16] &&
    keeps w1476.S2 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1476.S2.reg .rax == some (.bin .sub .W32 (.load 1 0 4) (.lit 1)) && w1476.S2.reg .rsp == some (.ptr 0 32) &&
    w1476.S2.reg .r13 == some (.bin .add .W64 (.lit 32) (.reg .r13)) && w1476.S2.mem == [] &&
    w1476.S2.regions == [2400, 16, 24, 16, 16, 16] &&
    keeps w1476.S3 [.rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w1476.S3.reg .rax == some (.bin .sub .W32 (.load 1 0 4) (.lit 1)) && w1476.S3.reg .rbx == some (.load 2 0 8) &&
    w1476.S3.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) && w1476.S3.reg .rsp == some (.ptr 0 32) &&
    w1476.S3.reg .r14 == some (.load 1 8 8) && w1476.S3.reg .r15 == some (.bin .shl .W64 (.reg .rdx) (.lit 4)) &&
    loadSym w1476.S3.mem 0 1456 8 == .bin .add .W64 (.reg .rdx) (.lit 1) &&
    loadSym w1476.S3.mem 3 8 8 == .load 2 0 8 && loadSym w1476.S3.mem 3 0 8 == .load 1 8 8 &&
    writesWithin w1476.S3 [(0, 1456, 1464), (3, 0, 16)] && w1476.S3.regions == [2400, 16, 24, 16, 16, 16] &&
    keeps w1476.S4 [.rsi, .rdi, .rbp, .r9, .r10, .r11, .r12] &&
    w1476.S4.reg .rax == some (.bin .shl .W64 (.load 0 448 8) (.lit 4)) &&
    w1476.S4.reg .rbx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) && w1476.S4.reg .rcx == some (.load 0 440 8) &&
    w1476.S4.reg .rdx == some (.load 2 0 8) && w1476.S4.reg .rsp == some (.ptr 0 32) &&
    w1476.S4.reg .r8 == some (.bin .add .W64 (.load 0 448 8) (.lit 1)) &&
    w1476.S4.reg .r13 == some (.bin .add .W64 (.lit 32) (.reg .r13)) && w1476.S4.reg .r14 == some (.load 4 8 8) &&
    w1476.S4.reg .r15 == some (.bin .shl .W64 (.reg .rdx) (.lit 4)) &&
    loadSym w1476.S4.mem 0 448 8 == .bin .add .W64 (.load 0 448 8) (.lit 1) &&
    loadSym w1476.S4.mem 5 8 8 == .load 4 8 8 && loadSym w1476.S4.mem 5 0 8 == .load 4 0 8 &&
    loadSym w1476.S4.mem 0 1456 8 == .bin .add .W64 (.reg .rdx) (.lit 1) &&
    loadSym w1476.S4.mem 3 8 8 == .load 2 0 8 && loadSym w1476.S4.mem 3 0 8 == .load 1 8 8 &&
    writesWithin w1476.S4 [(0, 448, 456), (0, 1456, 1464), (3, 0, 16), (5, 0, 16)] &&
    w1476.S4.regions == [2400, 16, 24, 16, 16, 16] && keeps w1476.S5 [.rbp, .r9, .r10, .r11, .r12] &&
    w1476.S5.reg .rax == some (.bin .shl .W64 (.load 0 448 8) (.lit 4)) &&
    w1476.S5.reg .rbx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) && w1476.S5.reg .rcx == some (.load 0 440 8) &&
    w1476.S5.reg .rdx == some (.load 2 0 8) && w1476.S5.reg .rsi == some (.load 0 48 8) &&
    w1476.S5.reg .rdi == some (.ptr 0 704) && w1476.S5.reg .rsp == some (.ptr 0 24) &&
    w1476.S5.reg .r8 == some (.bin .add .W64 (.load 0 448 8) (.lit 1)) &&
    w1476.S5.reg .r13 == some (.bin .add .W64 (.lit 32) (.reg .r13)) && w1476.S5.reg .r14 == some (.load 4 8 8) &&
    w1476.S5.reg .r15 == some (.bin .shl .W64 (.reg .rdx) (.lit 4)) && loadSym w1476.S5.mem 0 24 8 == .retAddr &&
    loadSym w1476.S5.mem 0 40 8 == .load 0 440 8 &&
    loadSym w1476.S5.mem 0 448 8 == .bin .add .W64 (.load 0 448 8) (.lit 1) &&
    loadSym w1476.S5.mem 5 8 8 == .load 4 8 8 && loadSym w1476.S5.mem 5 0 8 == .load 4 0 8 &&
    loadSym w1476.S5.mem 0 1456 8 == .bin .add .W64 (.reg .rdx) (.lit 1) &&
    loadSym w1476.S5.mem 3 8 8 == .load 2 0 8 && loadSym w1476.S5.mem 3 0 8 == .load 1 8 8 &&
    writesWithin w1476.S5 [(0, 24, 32), (0, 40, 48), (0, 448, 456), (0, 1456, 1464), (3, 0, 16), (5, 0, 16)] &&
    w1476.S5.regions == [2400, 16, 24, 16, 16, 16] && keeps w1476.S6 [.rsi, .rdi, .rbp, .r9, .r10, .r11, .r12] &&
    w1476.S6.reg .rax == some (.bin .shl .W64 (.load 0 448 8) (.lit 4)) && w1476.S6.reg .rbx == some (.load 4 0 8) &&
    w1476.S6.reg .rcx == some (.load 0 440 8) && w1476.S6.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) &&
    w1476.S6.reg .rsp == some (.ptr 0 32) && w1476.S6.reg .r8 == some (.bin .add .W64 (.load 0 448 8) (.lit 1)) &&
    w1476.S6.reg .r13 == some (.bin .add .W64 (.lit 32) (.reg .r13)) && w1476.S6.reg .r14 == some (.load 4 8 8) &&
    w1476.S6.reg .r15 == some (.bin .shl .W64 (.reg .rdx) (.lit 4)) &&
    loadSym w1476.S6.mem 0 448 8 == .bin .add .W64 (.load 0 448 8) (.lit 1) &&
    loadSym w1476.S6.mem 5 8 8 == .load 4 8 8 && loadSym w1476.S6.mem 5 0 8 == .load 4 0 8 &&
    loadSym w1476.S6.mem 0 1456 8 == .bin .add .W64 (.reg .rdx) (.lit 1) &&
    loadSym w1476.S6.mem 3 8 8 == .load 2 0 8 && loadSym w1476.S6.mem 3 0 8 == .load 1 8 8 &&
    writesWithin w1476.S6 [(0, 448, 456), (0, 1456, 1464), (3, 0, 16), (5, 0, 16)] &&
    w1476.S6.regions == [2400, 16, 24, 16, 16, 16] &&
    keeps w1476.S7 [.rcx, .rsi, .rbp, .r9, .r10, .r11, .r12, .r13] && w1476.S7.reg .rax == some (.load 0 176 8) &&
    w1476.S7.reg .rbx == some (.load 4 0 8) && w1476.S7.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) &&
    w1476.S7.reg .rdi == some (.ptr 0 432) && w1476.S7.reg .rsp == some (.ptr 0 24) &&
    w1476.S7.reg .r8 == some (.load 0 448 8) && w1476.S7.reg .r14 == some (.load 4 8 8) &&
    w1476.S7.reg .r15 == some (.bin .add .W64 (.reg .rdx) (.lit 1)) && loadSym w1476.S7.mem 0 24 8 == .retAddr &&
    loadSym w1476.S7.mem 0 144 8 == .load 0 448 8 &&
    loadSym w1476.S7.mem 0 1456 8 == .bin .add .W64 (.reg .rdx) (.lit 1) &&
    loadSym w1476.S7.mem 3 8 8 == .load 2 0 8 && loadSym w1476.S7.mem 3 0 8 == .load 1 8 8 &&
    writesWithin w1476.S7 [(0, 24, 32), (0, 144, 152), (0, 1456, 1464), (3, 0, 16)] &&
    w1476.S7.regions == [2400, 16, 24, 16, 16, 16] &&
    keeps w1476.S8 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w1476.S8.reg .rax == some (.bin .sub .W32 (.load 1 0 4) (.lit 1)) && w1476.S8.reg .rbx == some (.load 2 0 8) &&
    w1476.S8.reg .rdi == some (.ptr 0 1440) && w1476.S8.reg .rsp == some (.ptr 0 24) &&
    w1476.S8.reg .r12 == some (.reg .rdx) && w1476.S8.reg .r14 == some (.load 1 8 8) &&
    w1476.S8.reg .r15 == some (.bin .shl .W64 (.reg .rdx) (.lit 4)) && loadSym w1476.S8.mem 0 24 8 == .retAddr &&
    writesWithin w1476.S8 [(0, 24, 32)] && w1476.S8.regions == [2400, 16, 24, 16, 16, 16] &&
    keeps w1476.S9 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w1476.S9.reg .rax == some (.lit 0) && w1476.S9.reg .rbx == some (.load 2 0 8) &&
    w1476.S9.reg .rsp == some (.ptr 0 32) && w1476.S9.reg .r14 == some (.load 1 8 8) &&
    w1476.S9.reg .r15 == some (.bin .shl .W64 (.reg .rdx) (.lit 4)) && w1476.S9.mem == [] &&
    w1476.S9.regions == [2400, 16, 24, 16, 16, 16]) = true := by
  decide +kernel

theorem w1488_ok : (csOk w1488.S0 && keeps w1488.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1488.S0.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) && w1488.S0.reg .rsp == some (.ptr 0 32) &&
    w1488.S0.mem == [] && w1488.S0.regions == [2400, 16, 16, 24, 16, 16] && csOk w1488.S1 &&
    keeps w1488.S1 [.rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1488.S1.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) &&
    w1488.S1.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) && w1488.S1.reg .rsp == some (.ptr 0 32) &&
    loadSym w1488.S1.mem 0 1456 8 == .bin .add .W64 (.reg .rdx) (.lit 1) &&
    loadSym w1488.S1.mem 2 8 8 == .reg .rbx && loadSym w1488.S1.mem 2 0 8 == .reg .r14 &&
    writesWithin w1488.S1 [(0, 1456, 1464), (2, 0, 16)] && w1488.S1.regions == [2400, 16, 16, 24, 16, 16] &&
    keeps w1488.S2 [.rsi, .rdi, .rbp, .r9, .r10, .r11, .r12, .r15] &&
    w1488.S2.reg .rax == some (.bin .shl .W64 (.load 0 448 8) (.lit 4)) &&
    w1488.S2.reg .rbx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) && w1488.S2.reg .rcx == some (.load 0 440 8) &&
    w1488.S2.reg .rdx == some (.load 3 0 8) && w1488.S2.reg .rsp == some (.ptr 0 32) &&
    w1488.S2.reg .r8 == some (.bin .add .W64 (.load 0 448 8) (.lit 1)) &&
    w1488.S2.reg .r13 == some (.bin .add .W64 (.lit 32) (.reg .r13)) && w1488.S2.reg .r14 == some (.load 4 8 8) &&
    loadSym w1488.S2.mem 0 448 8 == .bin .add .W64 (.load 0 448 8) (.lit 1) &&
    loadSym w1488.S2.mem 5 8 8 == .load 4 8 8 && loadSym w1488.S2.mem 5 0 8 == .load 4 0 8 &&
    loadSym w1488.S2.mem 0 1456 8 == .bin .add .W64 (.reg .rdx) (.lit 1) &&
    loadSym w1488.S2.mem 2 8 8 == .reg .rbx && loadSym w1488.S2.mem 2 0 8 == .reg .r14 &&
    writesWithin w1488.S2 [(0, 448, 456), (0, 1456, 1464), (2, 0, 16), (5, 0, 16)] &&
    w1488.S2.regions == [2400, 16, 16, 24, 16, 16] && keeps w1488.S3 [.rbp, .r9, .r10, .r11, .r12, .r15] &&
    w1488.S3.reg .rax == some (.bin .shl .W64 (.load 0 448 8) (.lit 4)) &&
    w1488.S3.reg .rbx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) && w1488.S3.reg .rcx == some (.load 0 440 8) &&
    w1488.S3.reg .rdx == some (.load 3 0 8) && w1488.S3.reg .rsi == some (.load 0 48 8) &&
    w1488.S3.reg .rdi == some (.ptr 0 704) && w1488.S3.reg .rsp == some (.ptr 0 24) &&
    w1488.S3.reg .r8 == some (.bin .add .W64 (.load 0 448 8) (.lit 1)) &&
    w1488.S3.reg .r13 == some (.bin .add .W64 (.lit 32) (.reg .r13)) && w1488.S3.reg .r14 == some (.load 4 8 8) &&
    loadSym w1488.S3.mem 0 24 8 == .retAddr && loadSym w1488.S3.mem 0 40 8 == .load 0 440 8 &&
    loadSym w1488.S3.mem 0 448 8 == .bin .add .W64 (.load 0 448 8) (.lit 1) &&
    loadSym w1488.S3.mem 5 8 8 == .load 4 8 8 && loadSym w1488.S3.mem 5 0 8 == .load 4 0 8 &&
    loadSym w1488.S3.mem 0 1456 8 == .bin .add .W64 (.reg .rdx) (.lit 1) &&
    loadSym w1488.S3.mem 2 8 8 == .reg .rbx && loadSym w1488.S3.mem 2 0 8 == .reg .r14 &&
    writesWithin w1488.S3 [(0, 24, 32), (0, 40, 48), (0, 448, 456), (0, 1456, 1464), (2, 0, 16), (5, 0, 16)] &&
    w1488.S3.regions == [2400, 16, 16, 24, 16, 16] &&
    keeps w1488.S4 [.rsi, .rdi, .rbp, .r9, .r10, .r11, .r12, .r15] &&
    w1488.S4.reg .rax == some (.bin .shl .W64 (.load 0 448 8) (.lit 4)) && w1488.S4.reg .rbx == some (.load 4 0 8) &&
    w1488.S4.reg .rcx == some (.load 0 440 8) && w1488.S4.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) &&
    w1488.S4.reg .rsp == some (.ptr 0 32) && w1488.S4.reg .r8 == some (.bin .add .W64 (.load 0 448 8) (.lit 1)) &&
    w1488.S4.reg .r13 == some (.bin .add .W64 (.lit 32) (.reg .r13)) && w1488.S4.reg .r14 == some (.load 4 8 8) &&
    loadSym w1488.S4.mem 0 448 8 == .bin .add .W64 (.load 0 448 8) (.lit 1) &&
    loadSym w1488.S4.mem 5 8 8 == .load 4 8 8 && loadSym w1488.S4.mem 5 0 8 == .load 4 0 8 &&
    loadSym w1488.S4.mem 0 1456 8 == .bin .add .W64 (.reg .rdx) (.lit 1) &&
    loadSym w1488.S4.mem 2 8 8 == .reg .rbx && loadSym w1488.S4.mem 2 0 8 == .reg .r14 &&
    writesWithin w1488.S4 [(0, 448, 456), (0, 1456, 1464), (2, 0, 16), (5, 0, 16)] &&
    w1488.S4.regions == [2400, 16, 16, 24, 16, 16] &&
    keeps w1488.S5 [.rcx, .rsi, .rbp, .r9, .r10, .r11, .r12, .r13] && w1488.S5.reg .rax == some (.load 0 176 8) &&
    w1488.S5.reg .rbx == some (.load 4 0 8) && w1488.S5.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) &&
    w1488.S5.reg .rdi == some (.ptr 0 432) && w1488.S5.reg .rsp == some (.ptr 0 24) &&
    w1488.S5.reg .r8 == some (.load 0 448 8) && w1488.S5.reg .r14 == some (.load 4 8 8) &&
    w1488.S5.reg .r15 == some (.bin .add .W64 (.reg .rdx) (.lit 1)) && loadSym w1488.S5.mem 0 24 8 == .retAddr &&
    loadSym w1488.S5.mem 0 144 8 == .load 0 448 8 &&
    loadSym w1488.S5.mem 0 1456 8 == .bin .add .W64 (.reg .rdx) (.lit 1) &&
    loadSym w1488.S5.mem 2 8 8 == .reg .rbx && loadSym w1488.S5.mem 2 0 8 == .reg .r14 &&
    writesWithin w1488.S5 [(0, 24, 32), (0, 144, 152), (0, 1456, 1464), (2, 0, 16)] &&
    w1488.S5.regions == [2400, 16, 16, 24, 16, 16] &&
    keeps w1488.S6 [.rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w1488.S6.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) && w1488.S6.reg .rdi == some (.ptr 0 1440) &&
    w1488.S6.reg .rsp == some (.ptr 0 24) && w1488.S6.reg .r12 == some (.reg .rdx) &&
    loadSym w1488.S6.mem 0 24 8 == .retAddr && writesWithin w1488.S6 [(0, 24, 32)] &&
    w1488.S6.regions == [2400, 16, 16, 24, 16, 16] &&
    keeps w1488.S7 [.rax, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1488.S7.reg .rbx == some (.reg .rdx) && w1488.S7.reg .rdx == some (.load 3 0 8) &&
    w1488.S7.reg .rsp == some (.ptr 0 32) && w1488.S7.reg .r13 == some (.bin .add .W64 (.lit 32) (.reg .r13)) &&
    w1488.S7.mem == [] && w1488.S7.regions == [2400, 16, 16, 24, 16, 16] &&
    keeps w1488.S8 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1488.S8.reg .rbx == some (.reg .rdx) && w1488.S8.reg .rdx == some (.load 3 0 8) &&
    w1488.S8.reg .rsi == some (.load 0 48 8) && w1488.S8.reg .rdi == some (.ptr 0 704) &&
    w1488.S8.reg .rsp == some (.ptr 0 24) && w1488.S8.reg .r13 == some (.bin .add .W64 (.lit 32) (.reg .r13)) &&
    loadSym w1488.S8.mem 0 24 8 == .retAddr && loadSym w1488.S8.mem 0 40 8 == .reg .rcx &&
    writesWithin w1488.S8 [(0, 24, 32), (0, 40, 48)] && w1488.S8.regions == [2400, 16, 16, 24, 16, 16] &&
    keeps w1488.S9 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1488.S9.reg .rsp == some (.ptr 0 32) && w1488.S9.reg .r13 == some (.bin .add .W64 (.lit 32) (.reg .r13)) &&
    w1488.S9.mem == [] && w1488.S9.regions == [2400, 16, 16, 24, 16, 16]) = true := by
  decide +kernel

theorem w1503_ok : (keeps w1503.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w1503.S0.reg .rdx == some (.bin .add .W64 (.reg .r12) (.lit 1)) && w1503.S0.reg .rsi == some (.load 0 40 8) &&
    w1503.S0.reg .rdi == some (.load 0 56 8) && w1503.S0.reg .rsp == some (.ptr 0 32) &&
    w1503.S0.reg .r12 == some (.load 0 1448 8) &&
    loadSym w1503.S0.mem 0 1456 8 == .bin .add .W64 (.reg .r12) (.lit 1) &&
    loadSym w1503.S0.mem 1 8 8 == .reg .rbx && loadSym w1503.S0.mem 1 0 8 == .reg .r14 &&
    writesWithin w1503.S0 [(0, 1456, 1464), (1, 0, 16)] && w1503.S0.regions == [2400, 16, 16, 16, 24] &&
    keeps w1503.S1 [.rbp, .r9, .r10, .r11, .r15] &&
    w1503.S1.reg .rax == some (.bin .shl .W64 (.load 0 448 8) (.lit 4)) &&
    w1503.S1.reg .rbx == some (.bin .add .W64 (.reg .r12) (.lit 1)) && w1503.S1.reg .rcx == some (.load 0 440 8) &&
    w1503.S1.reg .rdx == some (.load 4 0 8) && w1503.S1.reg .rsi == some (.load 0 40 8) &&
    w1503.S1.reg .rdi == some (.load 0 56 8) && w1503.S1.reg .rsp == some (.ptr 0 32) &&
    w1503.S1.reg .r8 == some (.bin .add .W64 (.load 0 448 8) (.lit 1)) &&
    w1503.S1.reg .r12 == some (.load 0 1448 8) && w1503.S1.reg .r13 == some (.bin .add .W64 (.lit 32) (.reg .r13)) &&
    w1503.S1.reg .r14 == some (.load 2 8 8) &&
    loadSym w1503.S1.mem 0 448 8 == .bin .add .W64 (.load 0 448 8) (.lit 1) &&
    loadSym w1503.S1.mem 3 8 8 == .load 2 8 8 && loadSym w1503.S1.mem 3 0 8 == .load 2 0 8 &&
    loadSym w1503.S1.mem 0 1456 8 == .bin .add .W64 (.reg .r12) (.lit 1) &&
    loadSym w1503.S1.mem 1 8 8 == .reg .rbx && loadSym w1503.S1.mem 1 0 8 == .reg .r14 &&
    writesWithin w1503.S1 [(0, 448, 456), (0, 1456, 1464), (1, 0, 16), (3, 0, 16)] &&
    w1503.S1.regions == [2400, 16, 16, 16, 24] && keeps w1503.S2 [.rbp, .r9, .r10, .r11, .r15] &&
    w1503.S2.reg .rax == some (.bin .shl .W64 (.load 0 448 8) (.lit 4)) &&
    w1503.S2.reg .rbx == some (.bin .add .W64 (.reg .r12) (.lit 1)) && w1503.S2.reg .rcx == some (.load 0 440 8) &&
    w1503.S2.reg .rdx == some (.load 4 0 8) && w1503.S2.reg .rsi == some (.load 0 48 8) &&
    w1503.S2.reg .rdi == some (.ptr 0 704) && w1503.S2.reg .rsp == some (.ptr 0 24) &&
    w1503.S2.reg .r8 == some (.bin .add .W64 (.load 0 448 8) (.lit 1)) &&
    w1503.S2.reg .r12 == some (.load 0 1448 8) && w1503.S2.reg .r13 == some (.bin .add .W64 (.lit 32) (.reg .r13)) &&
    w1503.S2.reg .r14 == some (.load 2 8 8) && loadSym w1503.S2.mem 0 24 8 == .retAddr &&
    loadSym w1503.S2.mem 0 40 8 == .load 0 440 8 &&
    loadSym w1503.S2.mem 0 448 8 == .bin .add .W64 (.load 0 448 8) (.lit 1) &&
    loadSym w1503.S2.mem 3 8 8 == .load 2 8 8 && loadSym w1503.S2.mem 3 0 8 == .load 2 0 8 &&
    loadSym w1503.S2.mem 0 1456 8 == .bin .add .W64 (.reg .r12) (.lit 1) &&
    loadSym w1503.S2.mem 1 8 8 == .reg .rbx && loadSym w1503.S2.mem 1 0 8 == .reg .r14 &&
    writesWithin w1503.S2 [(0, 24, 32), (0, 40, 48), (0, 448, 456), (0, 1456, 1464), (1, 0, 16), (3, 0, 16)] &&
    w1503.S2.regions == [2400, 16, 16, 16, 24] && keeps w1503.S3 [.rbp, .r9, .r10, .r11, .r15] &&
    w1503.S3.reg .rax == some (.bin .shl .W64 (.load 0 448 8) (.lit 4)) && w1503.S3.reg .rbx == some (.load 2 0 8) &&
    w1503.S3.reg .rcx == some (.load 0 440 8) && w1503.S3.reg .rdx == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w1503.S3.reg .rsi == some (.load 0 40 8) && w1503.S3.reg .rdi == some (.load 0 56 8) &&
    w1503.S3.reg .rsp == some (.ptr 0 32) && w1503.S3.reg .r8 == some (.bin .add .W64 (.load 0 448 8) (.lit 1)) &&
    w1503.S3.reg .r12 == some (.load 0 1448 8) && w1503.S3.reg .r13 == some (.bin .add .W64 (.lit 32) (.reg .r13)) &&
    w1503.S3.reg .r14 == some (.load 2 8 8) &&
    loadSym w1503.S3.mem 0 448 8 == .bin .add .W64 (.load 0 448 8) (.lit 1) &&
    loadSym w1503.S3.mem 3 8 8 == .load 2 8 8 && loadSym w1503.S3.mem 3 0 8 == .load 2 0 8 &&
    loadSym w1503.S3.mem 0 1456 8 == .bin .add .W64 (.reg .r12) (.lit 1) &&
    loadSym w1503.S3.mem 1 8 8 == .reg .rbx && loadSym w1503.S3.mem 1 0 8 == .reg .r14 &&
    writesWithin w1503.S3 [(0, 448, 456), (0, 1456, 1464), (1, 0, 16), (3, 0, 16)] &&
    w1503.S3.regions == [2400, 16, 16, 16, 24] && keeps w1503.S4 [.rcx, .rbp, .r9, .r10, .r11, .r13] &&
    w1503.S4.reg .rax == some (.load 0 176 8) && w1503.S4.reg .rbx == some (.load 2 0 8) &&
    w1503.S4.reg .rdx == some (.bin .add .W64 (.reg .r12) (.lit 1)) && w1503.S4.reg .rsi == some (.load 0 40 8) &&
    w1503.S4.reg .rdi == some (.ptr 0 432) && w1503.S4.reg .rsp == some (.ptr 0 24) &&
    w1503.S4.reg .r8 == some (.load 0 448 8) && w1503.S4.reg .r12 == some (.load 0 1448 8) &&
    w1503.S4.reg .r14 == some (.load 2 8 8) && w1503.S4.reg .r15 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    loadSym w1503.S4.mem 0 24 8 == .retAddr && loadSym w1503.S4.mem 0 144 8 == .load 0 448 8 &&
    loadSym w1503.S4.mem 0 1456 8 == .bin .add .W64 (.reg .r12) (.lit 1) &&
    loadSym w1503.S4.mem 1 8 8 == .reg .rbx && loadSym w1503.S4.mem 1 0 8 == .reg .r14 &&
    writesWithin w1503.S4 [(0, 24, 32), (0, 144, 152), (0, 1456, 1464), (1, 0, 16)] &&
    w1503.S4.regions == [2400, 16, 16, 16, 24]) = true := by
  decide +kernel

theorem w1525_ok : (keeps w1525.S0 [.rbp, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1525.S0.reg .rax == some (.bin .shl .W64 (.load 0 144 8) (.lit 4)) && w1525.S0.reg .rbx == some (.reg .r15) &&
    w1525.S0.reg .rcx == some (.load 0 440 8) && w1525.S0.reg .rdx == some (.load 2 0 8) &&
    w1525.S0.reg .rsi == some (.load 0 40 8) && w1525.S0.reg .rdi == some (.load 0 56 8) &&
    w1525.S0.reg .rsp == some (.ptr 0 32) && w1525.S0.reg .r8 == some (.bin .add .W64 (.load 0 144 8) (.lit 1)) &&
    w1525.S0.reg .r13 == some (.bin .add .W64 (.lit 32) (.reg .r13)) &&
    loadSym w1525.S0.mem 0 448 8 == .bin .add .W64 (.load 0 144 8) (.lit 1) &&
    loadSym w1525.S0.mem 1 8 8 == .reg .r14 && loadSym w1525.S0.mem 1 0 8 == .reg .rbx &&
    writesWithin w1525.S0 [(0, 448, 456), (1, 0, 16)] && w1525.S0.regions == [2400, 16, 24] &&
    keeps w1525.S1 [.rbp, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1525.S1.reg .rax == some (.bin .shl .W64 (.load 0 144 8) (.lit 4)) && w1525.S1.reg .rbx == some (.reg .r15) &&
    w1525.S1.reg .rcx == some (.load 0 440 8) && w1525.S1.reg .rdx == some (.load 2 0 8) &&
    w1525.S1.reg .rsi == some (.load 0 48 8) && w1525.S1.reg .rdi == some (.ptr 0 704) &&
    w1525.S1.reg .rsp == some (.ptr 0 24) && w1525.S1.reg .r8 == some (.bin .add .W64 (.load 0 144 8) (.lit 1)) &&
    w1525.S1.reg .r13 == some (.bin .add .W64 (.lit 32) (.reg .r13)) && loadSym w1525.S1.mem 0 24 8 == .retAddr &&
    loadSym w1525.S1.mem 0 40 8 == .load 0 440 8 &&
    loadSym w1525.S1.mem 0 448 8 == .bin .add .W64 (.load 0 144 8) (.lit 1) &&
    loadSym w1525.S1.mem 1 8 8 == .reg .r14 && loadSym w1525.S1.mem 1 0 8 == .reg .rbx &&
    writesWithin w1525.S1 [(0, 24, 32), (0, 40, 48), (0, 448, 456), (1, 0, 16)] &&
    w1525.S1.regions == [2400, 16, 24] && keeps w1525.S2 [.rbx, .rbp, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1525.S2.reg .rax == some (.bin .shl .W64 (.load 0 144 8) (.lit 4)) &&
    w1525.S2.reg .rcx == some (.load 0 440 8) && w1525.S2.reg .rdx == some (.reg .r15) &&
    w1525.S2.reg .rsi == some (.load 0 40 8) && w1525.S2.reg .rdi == some (.load 0 56 8) &&
    w1525.S2.reg .rsp == some (.ptr 0 32) && w1525.S2.reg .r8 == some (.bin .add .W64 (.load 0 144 8) (.lit 1)) &&
    w1525.S2.reg .r13 == some (.bin .add .W64 (.lit 32) (.reg .r13)) &&
    loadSym w1525.S2.mem 0 448 8 == .bin .add .W64 (.load 0 144 8) (.lit 1) &&
    loadSym w1525.S2.mem 1 8 8 == .reg .r14 && loadSym w1525.S2.mem 1 0 8 == .reg .rbx &&
    writesWithin w1525.S2 [(0, 448, 456), (1, 0, 16)] && w1525.S2.regions == [2400, 16, 24]) = true := by
  decide +kernel

theorem w1554_ok : (keeps w1554.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1554.S0.reg .rdx == some (.load 0 720 8) && w1554.S0.reg .rsi == some (.load 0 712 8) &&
    w1554.S0.reg .rdi == some (.load 0 80 8) && w1554.S0.reg .rsp == some (.ptr 0 24) &&
    w1554.S0.reg .r15 == some (.load 0 712 8) && loadSym w1554.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1554.S0 [(0, 24, 32)] && w1554.S0.regions == [2400]) = true := by
  decide +kernel

theorem w1559_ok : (keeps w1559.S0 [.rax, .rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1559.S0.reg .rcx == some (.load 0 56 8) && w1559.S0.reg .rdx == some (.reg .rbx) &&
    w1559.S0.reg .rsp == some (.ptr 0 32) && w1559.S0.reg .r13 == some (.load 0 72 8) &&
    w1559.S0.reg .r14 == some (.load 0 88 8) && w1559.S0.mem == [] && w1559.S0.regions == [2400] &&
    keeps w1559.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1559.S1.reg .rdi == some (.load 0 40 8) && w1559.S1.reg .rsp == some (.ptr 0 24) &&
    w1559.S1.reg .r13 == some (.load 0 72 8) && w1559.S1.reg .r14 == some (.load 0 88 8) &&
    loadSym w1559.S1.mem 0 24 8 == .retAddr && writesWithin w1559.S1 [(0, 24, 32)] && w1559.S1.regions == [2400] &&
    keeps w1559.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1559.S2.reg .rdi == some (.reg .r15) && w1559.S2.reg .rsp == some (.ptr 0 24) &&
    w1559.S2.reg .r13 == some (.load 0 72 8) && w1559.S2.reg .r14 == some (.load 0 88 8) &&
    loadSym w1559.S2.mem 0 24 8 == .retAddr && writesWithin w1559.S2 [(0, 24, 32)] &&
    w1559.S2.regions == [2400]) = true := by
  decide +kernel

theorem w1565_ok : (csOk w1565.S0 && keeps w1565.S0 [.rax, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1565.S0.reg .rcx == some (.load 0 56 8) && w1565.S0.reg .rdx == some (.reg .rbx) &&
    w1565.S0.reg .rsp == some (.ptr 0 32) && w1565.S0.mem == [] && w1565.S0.regions == [2400] && csOk w1565.S1 &&
    keeps w1565.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1565.S1.reg .rdi == some (.load 0 40 8) &&
    w1565.S1.reg .rsp == some (.ptr 0 24) && loadSym w1565.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1565.S1 [(0, 24, 32)] && w1565.S1.regions == [2400]) = true := by
  decide +kernel

end

end X86.Pilot.LeafBalanceW10
