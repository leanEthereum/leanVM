module

public import X86.Spec.Kit
public import X86.Code.F.Leaf_prove_balance
public meta import X86.Code.F.Leaf_prove_balance
public meta import X86.Sym

/-!
# `prove_balance`: walks `w938`, `w987`, `w1015`, `w1024`, `w1044`, `w1071`, `w1096`, `w1108`, `w1114`, `w1118`,
`w1119`, `w1132`

Walk `wI` starts at directive `I` of `Leaf_prove_balance`; the cuts are the loop heads, the frame's restores
and a join (`scripts/walkgen.py`). Region 0 is the frame (aligned to 32 bytes, its base 32 below RSP), or the
pushes and the return address in the entry and exit walks; further regions are the aliases each walk needs.
Each `wI_ok` decides the walk's leaves: registers, writes, regions.
-/

namespace X86.Pilot.LeafBalanceW6

open X86.Sym X86.Code.F.Leaf_prove_balance

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w938` from directive 938, `.LLeaf_prove_balance_119:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.reg
.r13)`. -/
def S938 : SState := ((init [2400, 408] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.ptr 0 32)
    (.reg .r13)) 1 0
/-- Walk `w987` from directive 987, `.LLeaf_prove_balance_124:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin
.mul .W64 (.reg .r10) (.lit 8))`. -/
def S987 : SState := ((init [2400, 1880] [(.r13, .ptr 0 896), (.r14, .ptr 0 192), (.rsp, .ptr 0 32)]).withAlign 0
    5).withAlias (.bin .add .W64 (.ptr 0 32) (.bin .mul .W64 (.reg .r10) (.lit 8))) 1 0
/-- Walk `w1015` from directive 1015, `.LLeaf_prove_balance_126:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.reg
.rsi)`, 2 at `.bin .add .W64 (.ptr 0 32) (.bin .mul .W64 (.reg .rsi) (.lit 2))`. -/
def S1015 : SState := (((init [2400, 1920, 176] [(.r10, .ptr 0 1944), (.r13, .ptr 0 896), (.r14, .ptr 0 192), (.rsp,
    .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.ptr 0 32) (.reg .rsi)) 1 0).withAlias (.bin .add .W64
    (.ptr 0 32) (.bin .mul .W64 (.reg .rsi) (.lit 2))) 2 0
/-- Walk `w1024` from directive 1024, `cmpq $1, %rdx`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin .mul .W64
(.reg .rsi) (.lit 4))`. -/
def S1024 : SState := ((init [2400, 704] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.ptr 0 32)
    (.bin .mul .W64 (.reg .rsi) (.lit 4))) 1 0
/-- Walk `w1044` from directive 1044, `.LLeaf_prove_balance_129:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.reg
.rax)`. -/
def S1044 : SState := ((init [2400, 1576] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.ptr 0 32)
    (.reg .rax)) 1 0
/-- Walk `w1071` from directive 1071, `movq %rax, %rcx`. -/
def S1071 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1096` from directive 1096, `vxorps %xmm0, %xmm0, %xmm0`. -/
def S1096 : SState := (init [2400] [(.r12, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1108` from directive 1108, `.LLeaf_prove_balance_135:`. -/
def S1108 : SState := (init [2400] [(.r15, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1114` from directive 1114, `movl $192, %edx`. -/
def S1114 : SState := (init [2400] [(.r15, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1118` from directive 1118, `xorl %eax, %eax`. -/
def S1118 : SState := (init [2400] [(.r15, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1119` from directive 1119, `.LLeaf_prove_balance_136:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.reg
.rax)`. -/
def S1119 : SState := ((init [2400, 880] [(.r15, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add
    .W64 (.ptr 0 32) (.reg .rax)) 1 0
/-- Walk `w1132` from directive 1132, `cmpq %rbx, %r12`. -/
def S1132 : SState := (init [2400] [(.r15, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0 5

sym_walk w938 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 938 S938
sym_walk w987 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 987 S987
sym_walk w1015 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1015 S1015
sym_walk w1024 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1024 S1024
sym_walk w1044 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1044 S1044
sym_walk w1071 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1071 S1071
sym_walk w1096 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1096 S1096
sym_walk w1108 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1108 S1108
sym_walk w1114 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1114 S1114
sym_walk w1118 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1118 S1118
sym_walk w1119 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1119 S1119
sym_walk w1132 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1132 S1132

theorem w938_ok : (keeps w938.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w938.S0.reg .rbx == some (.bin .shr .W64 (.reg .rbx) (.lit 6)) && w938.S0.reg .rsp == some (.ptr 0 32) &&
    w938.S0.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (.reg .rbx) (.lit 6)) (.reg .r12)) &&
    w938.S0.reg .r13 == some (.bin .add .W64 (.lit 24) (.reg .r13)) && loadSym w938.S0.mem 1 400 8 == .reg .rbx &&
    loadSym w938.S0.mem 1 392 8 == .reg .r15 && loadSym w938.S0.mem 1 384 8 == .reg .rbx &&
    writesWithin w938.S0 [(1, 384, 408)] && w938.S0.regions == [2400, 408] && keeps w938.S1 [.rbp, .r11, .r15] &&
    w938.S1.reg .rbx == some (.bin .shr .W64 (.reg .rbx) (.lit 6)) && w938.S1.reg .rcx == some (.load 0 584 8) &&
    w938.S1.reg .rdx == some (.load 0 592 8) && w938.S1.reg .rsi == some (.load 0 608 8) &&
    w938.S1.reg .rdi == some (.load 0 616 8) && w938.S1.reg .rsp == some (.ptr 0 32) &&
    w938.S1.reg .r8 == some (.load 0 632 8) && w938.S1.reg .r9 == some (.load 0 640 8) &&
    w938.S1.reg .r10 == some (.lit 0) &&
    w938.S1.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (.reg .rbx) (.lit 6)) (.reg .r12)) &&
    w938.S1.reg .r13 == some (.ptr 0 896) && w938.S1.reg .r14 == some (.ptr 0 192) &&
    loadSym w938.S1.mem 0 1592 8 == .vlane (.un .low .W256 (.reg .mm0)) 3 &&
    loadSym w938.S1.mem 0 1584 8 == .vlane (.un .low .W256 (.reg .mm0)) 2 &&
    loadSym w938.S1.mem 0 1576 8 == .vlane (.un .low .W256 (.reg .mm0)) 1 &&
    loadSym w938.S1.mem 0 1568 8 == .vlane (.un .low .W256 (.reg .mm0)) 0 &&
    loadSym w938.S1.mem 0 1560 8 == .vlane (.un .low .W256 (.reg .mm0)) 3 &&
    loadSym w938.S1.mem 0 1552 8 == .vlane (.un .low .W256 (.reg .mm0)) 2 &&
    loadSym w938.S1.mem 0 1544 8 == .vlane (.un .low .W256 (.reg .mm0)) 1 &&
    loadSym w938.S1.mem 0 1536 8 == .vlane (.un .low .W256 (.reg .mm0)) 0 &&
    loadSym w938.S1.mem 0 1528 8 == .vlane (.un .low .W256 (.reg .mm0)) 3 &&
    loadSym w938.S1.mem 0 1520 8 == .vlane (.un .low .W256 (.reg .mm0)) 2 &&
    loadSym w938.S1.mem 0 1512 8 == .vlane (.un .low .W256 (.reg .mm0)) 1 &&
    loadSym w938.S1.mem 0 1504 8 == .vlane (.un .low .W256 (.reg .mm0)) 0 &&
    loadSym w938.S1.mem 0 1496 8 == .vlane (.un .low .W256 (.reg .mm0)) 3 &&
    loadSym w938.S1.mem 0 1488 8 == .vlane (.un .low .W256 (.reg .mm0)) 2 &&
    loadSym w938.S1.mem 0 1480 8 == .vlane (.un .low .W256 (.reg .mm0)) 1 &&
    loadSym w938.S1.mem 0 1472 8 == .vlane (.un .low .W256 (.reg .mm0)) 0 &&
    loadSym w938.S1.mem 0 1440 1 == .lit 0 && loadSym w938.S1.mem 1 400 8 == .reg .rbx &&
    loadSym w938.S1.mem 1 392 8 == .reg .r15 && loadSym w938.S1.mem 1 384 8 == .reg .rbx &&
    writesWithin w938.S1 [(0, 680, 688), (0, 1440, 1441), (0, 1472, 1600), (1, 384, 408)] &&
    w938.S1.regions == [2400, 408] && keeps w938.S2 [.rbp, .r11, .r15] &&
    w938.S2.reg .rbx == some (.bin .shr .W64 (.reg .rbx) (.lit 6)) && w938.S2.reg .rcx == some (.load 0 584 8) &&
    w938.S2.reg .rdx == some (.load 0 592 8) && w938.S2.reg .rsi == some (.load 0 608 8) &&
    w938.S2.reg .rdi == some (.load 0 616 8) && w938.S2.reg .rsp == some (.ptr 0 32) &&
    w938.S2.reg .r8 == some (.load 0 632 8) && w938.S2.reg .r9 == some (.load 0 640 8) &&
    w938.S2.reg .r10 == some (.lit 0) &&
    w938.S2.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (.reg .rbx) (.lit 6)) (.reg .r12)) &&
    w938.S2.reg .r13 == some (.ptr 0 896) && w938.S2.reg .r14 == some (.ptr 0 192) &&
    loadSym w938.S2.mem 1 400 8 == .reg .rbx && loadSym w938.S2.mem 1 392 8 == .reg .r15 &&
    loadSym w938.S2.mem 1 384 8 == .reg .rbx &&
    writesWithin w938.S2 [(0, 680, 688), (0, 1440, 1441), (0, 1472, 1600), (1, 384, 408)] &&
    w938.S2.regions == [2400, 408]) = true := by
  decide +kernel

theorem w987_ok : (keeps w987.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r11, .r12, .r15] &&
    w987.S0.reg .rsp == some (.ptr 0 32) && w987.S0.reg .r10 == some (.bin .add .W64 (.reg .r10) (.lit 1)) &&
    w987.S0.reg .r13 == some (.ptr 0 896) && w987.S0.reg .r14 == some (.ptr 0 192) &&
    loadSym w987.S0.mem 1 1872 8 == .reg .rax && writesWithin w987.S0 [(1, 1872, 1880)] &&
    w987.S0.regions == [2400, 1880] && keeps w987.S1 [.rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r11, .r12, .r15] &&
    w987.S1.reg .rax == some (.load 0 1920 8) && w987.S1.reg .rsi == some (.lit 0) &&
    w987.S1.reg .rsp == some (.ptr 0 32) && w987.S1.reg .r10 == some (.ptr 0 1944) &&
    w987.S1.reg .r13 == some (.ptr 0 896) && w987.S1.reg .r14 == some (.ptr 0 192) &&
    loadSym w987.S1.mem 0 232 8 == .reg .r9 && loadSym w987.S1.mem 0 224 8 == .reg .r8 &&
    loadSym w987.S1.mem 0 216 8 == .reg .rdi && loadSym w987.S1.mem 0 208 8 == .reg .rsi &&
    loadSym w987.S1.mem 0 200 8 == .reg .rdx && loadSym w987.S1.mem 0 192 8 == .reg .rcx &&
    loadSym w987.S1.mem 0 1960 8 == .load 0 1920 8 && loadSym w987.S1.mem 0 1952 8 == .load 0 1912 8 &&
    loadSym w987.S1.mem 0 1944 8 == .load 0 1904 8 && loadSym w987.S1.mem 0 1936 8 == .lit 3 &&
    loadSym w987.S1.mem 0 1752 8 == .ptr 0 664 && loadSym w987.S1.mem 0 1744 8 == .ptr 0 1440 &&
    loadSym w987.S1.mem 0 1736 8 == .ptr 0 672 && loadSym w987.S1.mem 0 1728 8 == .ptr 0 680 &&
    loadSym w987.S1.mem 0 1720 8 == .ptr 0 432 && loadSym w987.S1.mem 1 1872 8 == .reg .rax &&
    writesWithin w987.S1 [(0, 192, 240), (0, 1720, 1760), (0, 1936, 1968), (1, 1872, 1880)] &&
    w987.S1.regions == [2400, 1880]) = true := by
  decide +kernel

theorem w1015_ok : (keeps w1015.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r11, .r12, .r15] &&
    w1015.S0.reg .rdi == some (.load 1 1912 8) && w1015.S0.reg .rsp == some (.ptr 0 32) &&
    w1015.S0.reg .r10 == some (.ptr 0 1944) && w1015.S0.reg .r13 == some (.ptr 0 896) &&
    w1015.S0.reg .r14 == some (.ptr 0 192) && w1015.S0.mem == [] && w1015.S0.regions == [2400, 1920, 176] &&
    keeps w1015.S1 [.rbx, .rsi, .rbp, .r9, .r11, .r12, .r15] && w1015.S1.reg .rax == some (.load 2 168 8) &&
    w1015.S1.reg .rcx == some (.load 2 168 8) && w1015.S1.reg .rdx == some (.lit 0) &&
    w1015.S1.reg .rdi == some (.load 1 1912 8) && w1015.S1.reg .rsp == some (.ptr 0 32) &&
    w1015.S1.reg .r8 == some (.load 2 160 8) && w1015.S1.reg .r10 == some (.ptr 0 1944) &&
    w1015.S1.reg .r13 == some (.ptr 0 896) && w1015.S1.reg .r14 == some (.ptr 0 192) && w1015.S1.mem == [] &&
    w1015.S1.regions == [2400, 1920, 176]) = true := by
  decide +kernel

theorem w1024_ok : (csOk w1024.S0 && keeps w1024.S0 [.rcx, .rdx, .rdi, .r8, .r9, .r10, .r11] &&
    w1024.S0.reg .rax == some (.bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.lit 18446744073709551615)) (.ite (.cmp .ult
      .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0))) &&
    w1024.S0.reg .rsi == some (.bin .add .W64 (.lit 8) (.reg .rsi)) && w1024.S0.reg .rsp == some (.ptr 0 32) &&
loadSym w1024.S0.mem 1 696 8 == .bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.lit 18446744073709551615)) (.ite (.cmp
      .ult .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0)) && loadSym w1024.S0.mem 1 688 8 == .reg .rcx &&
    loadSym w1024.S0.mem 1 680 8 == .reg .rdi && loadSym w1024.S0.mem 1 672 8 == .reg .r8 &&
    writesWithin w1024.S0 [(1, 672, 704)] && w1024.S0.regions == [2400, 704] &&
    keeps w1024.S1 [.rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1024.S1.reg .rax == some (.lit 56) && w1024.S1.reg .rsi == some (.bin .add .W64 (.lit 8) (.reg .rsi)) &&
    w1024.S1.reg .rsp == some (.ptr 0 32) && w1024.S1.reg .r15 == some (.load 0 728 8) &&
    loadSym w1024.S1.mem 0 1624 8 == .load 0 728 8 && loadSym w1024.S1.mem 0 1616 8 == .load 0 720 8 &&
    loadSym w1024.S1.mem 0 1608 8 == .load 0 712 8 && loadSym w1024.S1.mem 0 1600 8 == .load 0 704 8 &&
    loadSym w1024.S1.mem 0 1656 8 == .load 0 760 8 && loadSym w1024.S1.mem 0 1648 8 == .load 0 752 8 &&
    loadSym w1024.S1.mem 0 1640 8 == .load 0 744 8 && loadSym w1024.S1.mem 0 1632 8 == .load 0 736 8 &&
    loadSym w1024.S1.mem 0 1688 8 == .load 0 792 8 && loadSym w1024.S1.mem 0 1680 8 == .load 0 784 8 &&
    loadSym w1024.S1.mem 0 1672 8 == .load 0 776 8 && loadSym w1024.S1.mem 0 1664 8 == .load 0 768 8 &&
    loadSym w1024.S1.mem 0 1928 8 == .lit 3 &&
loadSym w1024.S1.mem 1 696 8 == .bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.lit 18446744073709551615)) (.ite (.cmp
      .ult .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0)) && loadSym w1024.S1.mem 1 688 8 == .reg .rcx &&
    loadSym w1024.S1.mem 1 680 8 == .reg .rdi && loadSym w1024.S1.mem 1 672 8 == .reg .r8 &&
    writesWithin w1024.S1 [(0, 1600, 1696), (0, 1928, 1936), (1, 672, 704)] &&
    w1024.S1.regions == [2400, 704]) = true := by
  decide +kernel

theorem w1044_ok : (keeps w1044.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1044.S0.reg .rax == some (.bin .add .W64 (.lit 32) (.reg .rax)) && w1044.S0.reg .rcx == some (.reg .r15) &&
    w1044.S0.reg .rsp == some (.ptr 0 32) &&
    w1044.S0.reg .r15 == some (.ite (.and (.not (.cmp .ult .W64 (.reg .r15) (.load 1 1568 8))) (.not (.cmp .eq .W64
      (.reg
      .r15) (.load 1 1568 8)))) (.reg .r15) (.load 1 1568 8)) && w1044.S0.mem == [] &&
    w1044.S0.regions == [2400, 1576] && keeps w1044.S1 [.rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1044.S1.reg .rax == some (.ptr 0 1120) && w1044.S1.reg .rcx == some (.lit 8) &&
    w1044.S1.reg .rdx == some (.ptr 0 704) && w1044.S1.reg .rsp == some (.ptr 0 24) &&
    w1044.S1.reg .r12 == some (.ptr 0 704) &&
    w1044.S1.reg .r15 == some (.ite (.and (.not (.cmp .ult .W64 (.reg .r15) (.load 1 1568 8))) (.not (.cmp .eq .W64
      (.reg
      .r15) (.load 1 1568 8)))) (.reg .r15) (.load 1 1568 8)) && loadSym w1044.S1.mem 0 24 8 == .retAddr &&
    loadSym w1044.S1.mem 0 736 8 == .lit 8 && loadSym w1044.S1.mem 0 40 8 == .lit 8 &&
    loadSym w1044.S1.mem 0 728 8 == .ptr 0 1120 && loadSym w1044.S1.mem 0 720 8 == .ptr 0 696 &&
    loadSym w1044.S1.mem 0 712 8 == .ptr 0 688 && loadSym w1044.S1.mem 0 704 8 == .ptr 0 111 &&
    loadSym w1044.S1.mem 0 72 8 == .lit 0 && loadSym w1044.S1.mem 0 1128 8 == .ptr 0 1720 &&
    loadSym w1044.S1.mem 0 1120 8 == .ptr 0 1600 &&
loadSym w1044.S1.mem 0 688 8 == .ite (.and (.not (.cmp .ult .W64 (.reg .r15) (.load 1 1568 8))) (.not (.cmp .eq .W64
      (.reg .r15) (.load 1 1568 8)))) (.reg .r15) (.load 1 1568 8) &&
    writesWithin w1044.S1 [(0, 24, 32), (0, 40, 48), (0, 72, 80), (0, 688, 744), (0, 1120, 1136)] &&
    w1044.S1.regions == [2400, 1576] && keeps w1044.S2 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1044.S2.reg .rcx == some (.reg .r15) && w1044.S2.reg .rsi == some (.lit 8) &&
    w1044.S2.reg .rsp == some (.ptr 0 24) &&
    w1044.S2.reg .r15 == some (.ite (.and (.not (.cmp .ult .W64 (.reg .r15) (.load 1 1568 8))) (.not (.cmp .eq .W64
      (.reg
      .r15) (.load 1 1568 8)))) (.reg .r15) (.load 1 1568 8)) && loadSym w1044.S2.mem 0 24 8 == .retAddr &&
    loadSym w1044.S2.mem 0 1128 8 == .ptr 0 1720 && loadSym w1044.S2.mem 0 1120 8 == .ptr 0 1600 &&
loadSym w1044.S2.mem 0 688 8 == .ite (.and (.not (.cmp .ult .W64 (.reg .r15) (.load 1 1568 8))) (.not (.cmp .eq .W64
      (.reg .r15) (.load 1 1568 8)))) (.reg .r15) (.load 1 1568 8) &&
    writesWithin w1044.S2 [(0, 24, 32), (0, 688, 704), (0, 1120, 1136)] &&
    w1044.S2.regions == [2400, 1576]) = true := by
  decide +kernel

theorem w1071_ok : (csOk w1071.S0 && keeps w1071.S0 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1071.S0.reg .rcx == some (.reg .rax) && w1071.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w1071.S0.mem 0 72 8 == .reg .r12 && writesWithin w1071.S0 [(0, 72, 80)] && w1071.S0.regions == [2400] &&
    keeps w1071.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] && w1071.S1.reg .rax == some (.ptr 0 1120) &&
    w1071.S1.reg .rcx == some (.reg .rax) && w1071.S1.reg .rdx == some (.ptr 0 704) &&
    w1071.S1.reg .rdi == some (.reg .r12) && w1071.S1.reg .rsp == some (.ptr 0 24) &&
    w1071.S1.reg .r12 == some (.ptr 0 704) && loadSym w1071.S1.mem 0 24 8 == .retAddr &&
    loadSym w1071.S1.mem 0 736 8 == .reg .rax && loadSym w1071.S1.mem 0 40 8 == .reg .rax &&
    loadSym w1071.S1.mem 0 728 8 == .ptr 0 1120 && loadSym w1071.S1.mem 0 720 8 == .ptr 0 696 &&
    loadSym w1071.S1.mem 0 712 8 == .ptr 0 688 && loadSym w1071.S1.mem 0 704 8 == .ptr 0 111 &&
    loadSym w1071.S1.mem 0 72 8 == .reg .r12 &&
    writesWithin w1071.S1 [(0, 24, 32), (0, 40, 48), (0, 72, 80), (0, 704, 744)] &&
    w1071.S1.regions == [2400]) = true := by
  decide +kernel

theorem w1096_ok : (keeps w1096.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w1096.S0.reg .rdx == some (.lit 192) && w1096.S0.reg .rsi == some (.reg .r14) &&
    w1096.S0.reg .rdi == some (.ptr 0 1248) && w1096.S0.reg .rsp == some (.ptr 0 24) &&
    w1096.S0.reg .r12 == some (.ptr 0 704) && loadSym w1096.S0.mem 0 24 8 == .retAddr &&
    loadSym w1096.S0.mem 0 216 8 == .lit 0 && loadSym w1096.S0.mem 0 208 8 == .lit 0 &&
    loadSym w1096.S0.mem 0 200 8 == .lit 0 && loadSym w1096.S0.mem 0 192 8 == .lit 0 &&
    loadSym w1096.S0.mem 0 248 8 == .lit 0 && loadSym w1096.S0.mem 0 240 8 == .lit 0 &&
    loadSym w1096.S0.mem 0 232 8 == .lit 0 && loadSym w1096.S0.mem 0 224 8 == .lit 0 &&
    loadSym w1096.S0.mem 0 280 8 == .lit 0 && loadSym w1096.S0.mem 0 272 8 == .lit 0 &&
    loadSym w1096.S0.mem 0 264 8 == .lit 0 && loadSym w1096.S0.mem 0 256 8 == .lit 0 &&
    loadSym w1096.S0.mem 0 312 8 == .lit 0 && loadSym w1096.S0.mem 0 304 8 == .lit 0 &&
    loadSym w1096.S0.mem 0 296 8 == .lit 0 && loadSym w1096.S0.mem 0 288 8 == .lit 0 &&
    loadSym w1096.S0.mem 0 344 8 == .lit 0 && loadSym w1096.S0.mem 0 336 8 == .lit 0 &&
    loadSym w1096.S0.mem 0 328 8 == .lit 0 && loadSym w1096.S0.mem 0 320 8 == .lit 0 &&
    loadSym w1096.S0.mem 0 376 8 == .lit 0 && loadSym w1096.S0.mem 0 368 8 == .lit 0 &&
    loadSym w1096.S0.mem 0 360 8 == .lit 0 && loadSym w1096.S0.mem 0 352 8 == .lit 0 &&
    writesWithin w1096.S0 [(0, 24, 32), (0, 192, 384)] && w1096.S0.regions == [2400] &&
    keeps w1096.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w1096.S1.reg .rdi == some (.load 0 40 8) && w1096.S1.reg .rsp == some (.ptr 0 24) &&
    w1096.S1.reg .r12 == some (.ptr 0 704) && loadSym w1096.S1.mem 0 24 8 == .retAddr &&
    loadSym w1096.S1.mem 0 216 8 == .lit 0 && loadSym w1096.S1.mem 0 208 8 == .lit 0 &&
    loadSym w1096.S1.mem 0 200 8 == .lit 0 && loadSym w1096.S1.mem 0 192 8 == .lit 0 &&
    loadSym w1096.S1.mem 0 248 8 == .lit 0 && loadSym w1096.S1.mem 0 240 8 == .lit 0 &&
    loadSym w1096.S1.mem 0 232 8 == .lit 0 && loadSym w1096.S1.mem 0 224 8 == .lit 0 &&
    loadSym w1096.S1.mem 0 280 8 == .lit 0 && loadSym w1096.S1.mem 0 272 8 == .lit 0 &&
    loadSym w1096.S1.mem 0 264 8 == .lit 0 && loadSym w1096.S1.mem 0 256 8 == .lit 0 &&
    loadSym w1096.S1.mem 0 312 8 == .lit 0 && loadSym w1096.S1.mem 0 304 8 == .lit 0 &&
    loadSym w1096.S1.mem 0 296 8 == .lit 0 && loadSym w1096.S1.mem 0 288 8 == .lit 0 &&
    loadSym w1096.S1.mem 0 344 8 == .lit 0 && loadSym w1096.S1.mem 0 336 8 == .lit 0 &&
    loadSym w1096.S1.mem 0 328 8 == .lit 0 && loadSym w1096.S1.mem 0 320 8 == .lit 0 &&
    loadSym w1096.S1.mem 0 376 8 == .lit 0 && loadSym w1096.S1.mem 0 368 8 == .lit 0 &&
    loadSym w1096.S1.mem 0 360 8 == .lit 0 && loadSym w1096.S1.mem 0 352 8 == .lit 0 &&
    writesWithin w1096.S1 [(0, 24, 32), (0, 192, 384)] && w1096.S1.regions == [2400] &&
    keeps w1096.S2 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1096.S2.reg .rbx == some (.bin .add .W64 (.load 0 40 8) (.reg .rbx)) && w1096.S2.reg .rsp == some (.ptr 0 32) &&
    w1096.S2.reg .r12 == some (.load 0 40 8) && w1096.S2.reg .r15 == some (.ptr 0 704) &&
    loadSym w1096.S2.mem 0 216 8 == .lit 0 && loadSym w1096.S2.mem 0 208 8 == .lit 0 &&
    loadSym w1096.S2.mem 0 200 8 == .lit 0 && loadSym w1096.S2.mem 0 192 8 == .lit 0 &&
    loadSym w1096.S2.mem 0 248 8 == .lit 0 && loadSym w1096.S2.mem 0 240 8 == .lit 0 &&
    loadSym w1096.S2.mem 0 232 8 == .lit 0 && loadSym w1096.S2.mem 0 224 8 == .lit 0 &&
    loadSym w1096.S2.mem 0 280 8 == .lit 0 && loadSym w1096.S2.mem 0 272 8 == .lit 0 &&
    loadSym w1096.S2.mem 0 264 8 == .lit 0 && loadSym w1096.S2.mem 0 256 8 == .lit 0 &&
    loadSym w1096.S2.mem 0 312 8 == .lit 0 && loadSym w1096.S2.mem 0 304 8 == .lit 0 &&
    loadSym w1096.S2.mem 0 296 8 == .lit 0 && loadSym w1096.S2.mem 0 288 8 == .lit 0 &&
    loadSym w1096.S2.mem 0 344 8 == .lit 0 && loadSym w1096.S2.mem 0 336 8 == .lit 0 &&
    loadSym w1096.S2.mem 0 328 8 == .lit 0 && loadSym w1096.S2.mem 0 320 8 == .lit 0 &&
    loadSym w1096.S2.mem 0 376 8 == .lit 0 && loadSym w1096.S2.mem 0 368 8 == .lit 0 &&
    loadSym w1096.S2.mem 0 360 8 == .lit 0 && loadSym w1096.S2.mem 0 352 8 == .lit 0 &&
    writesWithin w1096.S2 [(0, 192, 384)] && w1096.S2.regions == [2400]) = true := by
  decide +kernel

theorem w1108_ok : (keeps w1108.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1108.S0.reg .rdx == some (.lit 192) && w1108.S0.reg .rsi == some (.reg .r14) &&
    w1108.S0.reg .rdi == some (.ptr 0 704) && w1108.S0.reg .rsp == some (.ptr 0 24) &&
    w1108.S0.reg .r15 == some (.ptr 0 704) && loadSym w1108.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1108.S0 [(0, 24, 32)] && w1108.S0.regions == [2400]) = true := by
  decide +kernel

theorem w1114_ok : (keeps w1114.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1114.S0.reg .rdx == some (.lit 192) && w1114.S0.reg .rsi == some (.reg .r12) &&
    w1114.S0.reg .rdi == some (.reg .r13) && w1114.S0.reg .rsp == some (.ptr 0 24) &&
    w1114.S0.reg .r15 == some (.ptr 0 704) && loadSym w1114.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1114.S0 [(0, 24, 32)] && w1114.S0.regions == [2400]) = true := by
  decide +kernel

theorem w1118_ok : (keeps w1118.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1118.S0.reg .rax == some (.lit 0) && w1118.S0.reg .rsp == some (.ptr 0 32) &&
    w1118.S0.reg .r15 == some (.ptr 0 704) && w1118.S0.mem == [] && w1118.S0.regions == [2400]) = true := by
  decide +kernel

theorem w1119_ok : (keeps w1119.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1119.S0.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) && w1119.S0.reg .rcx == some (.load 1 864 8) &&
    w1119.S0.reg .rdx == some (.load 1 872 8) && w1119.S0.reg .rsp == some (.ptr 0 32) &&
    w1119.S0.reg .r15 == some (.ptr 0 704) &&
    loadSym w1119.S0.mem 1 680 8 == .bin .xor .W64 (.load 1 680 8) (.load 1 872 8) &&
    loadSym w1119.S0.mem 1 672 8 == .bin .xor .W64 (.load 1 672 8) (.load 1 864 8) &&
    writesWithin w1119.S0 [(1, 672, 688)] && w1119.S0.regions == [2400, 880] &&
    keeps w1119.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1119.S1.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) && w1119.S1.reg .rcx == some (.load 1 864 8) &&
    w1119.S1.reg .rdx == some (.lit 192) && w1119.S1.reg .rsi == some (.ptr 0 704) &&
    w1119.S1.reg .rdi == some (.reg .r14) && w1119.S1.reg .rsp == some (.ptr 0 24) &&
    w1119.S1.reg .r12 == some (.bin .add .W64 (.lit 192) (.reg .r12)) && w1119.S1.reg .r15 == some (.ptr 0 704) &&
    loadSym w1119.S1.mem 0 24 8 == .retAddr &&
    loadSym w1119.S1.mem 1 680 8 == .bin .xor .W64 (.load 1 680 8) (.load 1 872 8) &&
    loadSym w1119.S1.mem 1 672 8 == .bin .xor .W64 (.load 1 672 8) (.load 1 864 8) &&
    writesWithin w1119.S1 [(0, 24, 32), (1, 672, 688)] && w1119.S1.regions == [2400, 880]) = true := by
  decide +kernel

theorem w1132_ok : (
    keeps w1132.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1132.S0.reg .rsp == some (.ptr 0 32) && w1132.S0.reg .r15 == some (.ptr 0 704) && w1132.S0.mem == [] &&
    w1132.S0.regions == [2400] && keeps w1132.S1 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1132.S1.reg .rdx == some (.lit 192) && w1132.S1.reg .rsi == some (.reg .r14) &&
    w1132.S1.reg .rdi == some (.ptr 0 1248) && w1132.S1.reg .rsp == some (.ptr 0 24) &&
    w1132.S1.reg .r15 == some (.ptr 0 704) && loadSym w1132.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1132.S1 [(0, 24, 32)] && w1132.S1.regions == [2400] &&
    keeps w1132.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1132.S2.reg .rdi == some (.load 0 40 8) && w1132.S2.reg .rsp == some (.ptr 0 24) &&
    w1132.S2.reg .r15 == some (.ptr 0 704) && loadSym w1132.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1132.S2 [(0, 24, 32)] && w1132.S2.regions == [2400]) = true := by
  decide +kernel

end

end X86.Pilot.LeafBalanceW6
