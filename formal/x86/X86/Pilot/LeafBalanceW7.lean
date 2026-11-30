module

public import X86.Spec.Kit
public import X86.Code.F.Leaf_prove_balance
public meta import X86.Code.F.Leaf_prove_balance
public meta import X86.Sym

/-!
# `prove_balance`: walks `w1140`, `w1146`, `w1151`, `w1157`, `w1170`, `w1174`, `w1191`, `w1197`, `w1204`, `w1226`,
`w1240`, `w1243`

Walk `wI` starts at directive `I` of `Leaf_prove_balance`; the cuts are the loop heads, the frame's restores
and a join (`scripts/walkgen.py`). Region 0 is the frame (aligned to 32 bytes, its base 32 below RSP), or the
pushes and the return address in the entry and exit walks; further regions are the aliases each walk needs.
Each `wI_ok` decides the walk's leaves: registers, writes, regions.
-/

namespace X86.Pilot.LeafBalanceW7

open X86.Sym X86.Code.F.Leaf_prove_balance

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w1140` from directive 1140, `.LLeaf_prove_balance_140:`. -/
def S1140 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1146` from directive 1146, `cmpb $1, 1408(%rsp)`. -/
def S1146 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1151` from directive 1151, `.LLeaf_prove_balance_142:`. -/
def S1151 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1157` from directive 1157, `.LLeaf_prove_balance_143:`; regions 1 at `.bin .add .W64 (.reg .rbx) (.bin
.mul .W64 (.reg .rax) (.lit 8))`, 2 at `.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .rax) (.lit 8))`, 3
at `.reg .r13`. -/
def S1157 : SState := ((((init [2400, 8, 8, 48] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.reg
    .rbx) (.bin .mul .W64 (.reg .rax) (.lit 8))) 1 0).withAlias (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg
    .rax) (.lit 8))) 2 0).withAlias (.reg .r13) 3 0
/-- Walk `w1170` from directive 1170, `cmpq $0, 24(%r13)`; regions 1 at `.reg .r13`, 2 at `.bin .add .W64 (.lit
24) (.reg .r13)`. -/
def S1170 : SState := (((init [2400, 40, 24] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r13) 1 0).withAlias
    (.bin .add .W64 (.lit 24) (.reg .r13)) 2 0
/-- Walk `w1174` from directive 1174, `.LLeaf_prove_balance_146:`; regions 1 at `.bin .add .W64 (.lit 24) (.reg
.r13)`. -/
def S1174 : SState := ((init [2400, 24] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.lit 24) (.reg
    .r13)) 1 0
/-- Walk `w1191` from directive 1191, `.LLeaf_prove_balance_173:`. -/
def S1191 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1197` from directive 1197, `.LLeaf_prove_balance_174:`; regions 1 at `.bin .add .W64 (.reg .rbx) (.reg
.r12)` -8. -/
def S1197 : SState := ((init [2400, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.reg .rbx)
    (.reg .r12)) 1 8
/-- Walk `w1204` from directive 1204, `movq %rdx, %rcx`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin .shl .W64
(.load 0 40 8) (.lit 4))`. -/
def S1204 : SState := ((init [2400, 688] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.ptr 0 32)
    (.bin .shl .W64 (.load 0 40 8) (.lit 4))) 1 0
/-- Walk `w1226` from directive 1226, `.LLeaf_prove_balance_177:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.reg
.rcx)`. -/
def S1226 : SState := ((init [2400, 176] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.ptr 0 32)
    (.reg .rcx)) 1 0
/-- Walk `w1240` from directive 1240, `movq %rbx, %rdi`. -/
def S1240 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1243` from directive 1243, `movq %rbx, %rdi`. -/
def S1243 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5

sym_walk w1140 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1140 S1140
sym_walk w1146 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1146 S1146
sym_walk w1151 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1151 S1151
sym_walk w1157 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1157 S1157
sym_walk w1170 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1170 S1170
sym_walk w1174 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1174 S1174
sym_walk w1191 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1191 S1191
sym_walk w1197 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1197 S1197
sym_walk w1204 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1204 S1204
sym_walk w1226 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1226 S1226
sym_walk w1240 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1240 S1240
sym_walk w1243 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1243 S1243

theorem w1140_ok : (csOk w1140.S0 && keeps w1140.S0 [.rax, .rcx, .r8, .r9, .r10, .r11] &&
    w1140.S0.reg .rdx == some (.lit 192) && w1140.S0.reg .rsi == some (.reg .r14) &&
    w1140.S0.reg .rdi == some (.ptr 0 1248) && w1140.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w1140.S0.mem 0 24 8 == .retAddr && writesWithin w1140.S0 [(0, 24, 32)] &&
    w1140.S0.regions == [2400]) = true := by
  decide +kernel

theorem w1146_ok : (csOk w1146.S0 && keeps w1146.S0 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w1146.S0.reg .rax == some (.load 0 48 8) && w1146.S0.reg .rdi == some (.ptr 0 1848) &&
    w1146.S0.reg .rsp == some (.ptr 0 24) && loadSym w1146.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1146.S0 [(0, 24, 32)] && w1146.S0.regions == [2400] &&
    keeps w1146.S1 [.rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1146.S1.reg .rax == some (.load 0 48 8) && w1146.S1.reg .rbx == some (.ptr 0 1384) &&
    w1146.S1.reg .rsi == some (.lit 0) && w1146.S1.reg .rsp == some (.ptr 0 32) && w1146.S1.mem == [] &&
    w1146.S1.regions == [2400] &&
    keeps w1146.S2 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1146.S2.reg .rbx == some (.ptr 0 432) && w1146.S2.reg .rsp == some (.ptr 0 32) &&
    w1146.S2.reg .r12 == some (.lit 0) && w1146.S2.reg .r15 == some (.ptr 0 576) && w1146.S2.mem == [] &&
    w1146.S2.regions == [2400]) = true := by
  decide +kernel

theorem w1151_ok : (keeps w1151.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1151.S0.reg .rax == some (.lit 0) && w1151.S0.reg .rsp == some (.ptr 0 32) &&
    w1151.S0.reg .r13 == some (.bin .add .W64 (.lit 400) (.bin .add .W64 (.ptr 0 32) (.bin .shl .W64 (.bin .add .W64
      (.reg
      .r12) (.bin .mul .W64 (.reg .r12) (.lit 2))) (.lit 4)))) && w1151.S0.mem == [] &&
    w1151.S0.regions == [2400]) = true := by
  decide +kernel

theorem w1157_ok : (csOk w1157.S0 && keeps w1157.S0 [.rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1157.S0.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) && w1157.S0.reg .rcx == some (.load 1 0 8) &&
    w1157.S0.reg .rdx == some (.load 2 0 8) && w1157.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w1157.S0.mem 2 0 8 == .load 1 0 8 && loadSym w1157.S0.mem 1 0 8 == .load 2 0 8 &&
    writesWithin w1157.S0 [(1, 0, 8), (2, 0, 8)] && w1157.S0.regions == [2400, 8, 8, 48] && csOk w1157.S1 &&
    keeps w1157.S1 [.r8, .r9, .r10, .r11] && w1157.S1.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) &&
    w1157.S1.reg .rcx == some (.lit 2) && w1157.S1.reg .rdx == some (.load 3 40 8) &&
    w1157.S1.reg .rsi == some (.load 3 32 8) && w1157.S1.reg .rdi == some (.ptr 0 704) &&
    w1157.S1.reg .rsp == some (.ptr 0 24) && loadSym w1157.S1.mem 0 24 8 == .retAddr &&
    loadSym w1157.S1.mem 2 0 8 == .load 1 0 8 && loadSym w1157.S1.mem 1 0 8 == .load 2 0 8 &&
    writesWithin w1157.S1 [(0, 24, 32), (1, 0, 8), (2, 0, 8)] && w1157.S1.regions == [2400, 8, 8, 48]) = true := by
  decide +kernel

theorem w1170_ok : (keeps w1170.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w1170.S0.reg .rax == some (.load 0 720 8) && w1170.S0.reg .rbx == some (.bin .add .W64 (.lit 48) (.reg .rbx)) &&
    w1170.S0.reg .rsp == some (.ptr 0 32) && w1170.S0.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w1170.S0.reg .r13 == some (.bin .add .W64 (.lit 24) (.reg .r13)) &&
    w1170.S0.reg .r15 == some (.bin .add .W64 (.lit 24) (.reg .r15)) &&
    loadSym w1170.S0.mem 2 16 8 == .load 0 720 8 && loadSym w1170.S0.mem 2 8 8 == .load 0 712 8 &&
    loadSym w1170.S0.mem 2 0 8 == .load 0 704 8 && writesWithin w1170.S0 [(2, 0, 24)] &&
    w1170.S0.regions == [2400, 40, 24] && keeps w1170.S1 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w1170.S1.reg .rax == some (.load 0 48 8) && w1170.S1.reg .rbx == some (.bin .add .W64 (.lit 48) (.reg .rbx)) &&
    w1170.S1.reg .rdi == some (.ptr 0 1848) && w1170.S1.reg .rsp == some (.ptr 0 24) &&
    w1170.S1.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w1170.S1.reg .r13 == some (.bin .add .W64 (.lit 24) (.reg .r13)) &&
    w1170.S1.reg .r15 == some (.bin .add .W64 (.lit 24) (.reg .r15)) && loadSym w1170.S1.mem 0 24 8 == .retAddr &&
    loadSym w1170.S1.mem 2 16 8 == .load 0 720 8 && loadSym w1170.S1.mem 2 8 8 == .load 0 712 8 &&
    loadSym w1170.S1.mem 2 0 8 == .load 0 704 8 && writesWithin w1170.S1 [(0, 24, 32), (2, 0, 24)] &&
    w1170.S1.regions == [2400, 40, 24] && keeps w1170.S2 [.rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w1170.S2.reg .rax == some (.load 0 48 8) && w1170.S2.reg .rbx == some (.ptr 0 1384) &&
    w1170.S2.reg .rsi == some (.lit 0) && w1170.S2.reg .rsp == some (.ptr 0 32) &&
    w1170.S2.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w1170.S2.reg .r13 == some (.bin .add .W64 (.lit 24) (.reg .r13)) &&
    w1170.S2.reg .r15 == some (.bin .add .W64 (.lit 24) (.reg .r15)) &&
    loadSym w1170.S2.mem 2 16 8 == .load 0 720 8 && loadSym w1170.S2.mem 2 8 8 == .load 0 712 8 &&
    loadSym w1170.S2.mem 2 0 8 == .load 0 704 8 && writesWithin w1170.S2 [(2, 0, 24)] &&
    w1170.S2.regions == [2400, 40, 24] && csOk w1170.S3 &&
    keeps w1170.S3 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1170.S3.reg .rdi == some (.load 1 32 8) &&
    w1170.S3.reg .rsp == some (.ptr 0 24) && loadSym w1170.S3.mem 0 24 8 == .retAddr &&
    writesWithin w1170.S3 [(0, 24, 32)] && w1170.S3.regions == [2400, 40, 24]) = true := by
  decide +kernel

theorem w1174_ok : (keeps w1174.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w1174.S0.reg .rax == some (.load 0 720 8) && w1174.S0.reg .rbx == some (.bin .add .W64 (.lit 48) (.reg .rbx)) &&
    w1174.S0.reg .rsp == some (.ptr 0 32) && w1174.S0.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w1174.S0.reg .r13 == some (.bin .add .W64 (.lit 24) (.reg .r13)) &&
    w1174.S0.reg .r15 == some (.bin .add .W64 (.lit 24) (.reg .r15)) &&
    loadSym w1174.S0.mem 1 16 8 == .load 0 720 8 && loadSym w1174.S0.mem 1 8 8 == .load 0 712 8 &&
    loadSym w1174.S0.mem 1 0 8 == .load 0 704 8 && writesWithin w1174.S0 [(1, 0, 24)] &&
    w1174.S0.regions == [2400, 24] && keeps w1174.S1 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w1174.S1.reg .rax == some (.load 0 48 8) && w1174.S1.reg .rbx == some (.bin .add .W64 (.lit 48) (.reg .rbx)) &&
    w1174.S1.reg .rdi == some (.ptr 0 1848) && w1174.S1.reg .rsp == some (.ptr 0 24) &&
    w1174.S1.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w1174.S1.reg .r13 == some (.bin .add .W64 (.lit 24) (.reg .r13)) &&
    w1174.S1.reg .r15 == some (.bin .add .W64 (.lit 24) (.reg .r15)) && loadSym w1174.S1.mem 0 24 8 == .retAddr &&
    loadSym w1174.S1.mem 1 16 8 == .load 0 720 8 && loadSym w1174.S1.mem 1 8 8 == .load 0 712 8 &&
    loadSym w1174.S1.mem 1 0 8 == .load 0 704 8 && writesWithin w1174.S1 [(0, 24, 32), (1, 0, 24)] &&
    w1174.S1.regions == [2400, 24] && keeps w1174.S2 [.rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w1174.S2.reg .rax == some (.load 0 48 8) && w1174.S2.reg .rbx == some (.ptr 0 1384) &&
    w1174.S2.reg .rsi == some (.lit 0) && w1174.S2.reg .rsp == some (.ptr 0 32) &&
    w1174.S2.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w1174.S2.reg .r13 == some (.bin .add .W64 (.lit 24) (.reg .r13)) &&
    w1174.S2.reg .r15 == some (.bin .add .W64 (.lit 24) (.reg .r15)) &&
    loadSym w1174.S2.mem 1 16 8 == .load 0 720 8 && loadSym w1174.S2.mem 1 8 8 == .load 0 712 8 &&
    loadSym w1174.S2.mem 1 0 8 == .load 0 704 8 && writesWithin w1174.S2 [(1, 0, 24)] &&
    w1174.S2.regions == [2400, 24]) = true := by
  decide +kernel

theorem w1191_ok : (keeps w1191.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1191.S0.reg .rax == some (.lit 0) && w1191.S0.reg .rcx == some (.lit 0) &&
    w1191.S0.reg .rsp == some (.ptr 0 32) && w1191.S0.reg .r12 == some (.lit 0) &&
    w1191.S0.reg .r15 == some (.load 0 144 8) && loadSym w1191.S0.mem 0 40 8 == .reg .rsi &&
    writesWithin w1191.S0 [(0, 40, 48)] && w1191.S0.regions == [2400]) = true := by
  decide +kernel

theorem w1197_ok : (keeps w1197.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1197.S0.reg .rdx == some (.reg .rax) && w1197.S0.reg .rsi == some (.reg .r15) &&
    w1197.S0.reg .rdi == some (.load 0 56 8) && w1197.S0.reg .rsp == some (.ptr 0 24) &&
    w1197.S0.reg .r13 == some (.load 1 0 8) && w1197.S0.reg .r14 == some (.load 1 8 8) &&
    loadSym w1197.S0.mem 0 24 8 == .retAddr && writesWithin w1197.S0 [(0, 24, 32)] &&
    w1197.S0.regions == [2400, 16]) = true := by
  decide +kernel

theorem w1204_ok : (keeps w1204.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w1204.S0.reg .rax == some (.bin .xor .W64 (.reg .rax) (.reg .r13)) &&
    w1204.S0.reg .rcx == some (.bin .xor .W64 (.reg .rdx) (.reg .r14)) && w1204.S0.reg .rsp == some (.ptr 0 32) &&
    w1204.S0.reg .r12 == some (.bin .add .W64 (.lit 18446744073709551552) (.reg .r12)) && w1204.S0.mem == [] &&
    w1204.S0.regions == [2400, 688] && keeps w1204.S1 [.rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w1204.S1.reg .rax == some (.bin .xor .W64 (.reg .rax) (.reg .r13)) &&
    w1204.S1.reg .rbx == some (.bin .add .W64 (.lit 16) (.reg .rbx)) &&
    w1204.S1.reg .rcx == some (.bin .xor .W64 (.reg .rdx) (.reg .r14)) &&
    w1204.S1.reg .rdx == some (.bin .shl .W64 (.load 0 40 8) (.lit 4)) &&
    w1204.S1.reg .rsi == some (.bin .add .W64 (.load 0 40 8) (.lit 1)) && w1204.S1.reg .rsp == some (.ptr 0 32) &&
    w1204.S1.reg .r12 == some (.bin .add .W64 (.lit 18446744073709551552) (.reg .r12)) &&
    loadSym w1204.S1.mem 1 680 8 == .bin .xor .W64 (.reg .rdx) (.reg .r14) &&
    loadSym w1204.S1.mem 1 672 8 == .bin .xor .W64 (.reg .rax) (.reg .r13) &&
    writesWithin w1204.S1 [(1, 672, 688)] && w1204.S1.regions == [2400, 688] &&
    keeps w1204.S2 [.rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] && w1204.S2.reg .rax == some (.lit 0) &&
    w1204.S2.reg .rbx == some (.bin .add .W64 (.lit 16) (.reg .rbx)) && w1204.S2.reg .rcx == some (.lit 0) &&
    w1204.S2.reg .rdx == some (.lit 0) && w1204.S2.reg .rsi == some (.bin .add .W64 (.load 0 40 8) (.lit 1)) &&
    w1204.S2.reg .rsp == some (.ptr 0 32) &&
    w1204.S2.reg .r12 == some (.bin .add .W64 (.lit 18446744073709551552) (.reg .r12)) &&
    loadSym w1204.S2.mem 0 216 8 == .load 0 728 8 && loadSym w1204.S2.mem 0 208 8 == .load 0 720 8 &&
    loadSym w1204.S2.mem 0 200 8 == .load 0 712 8 && loadSym w1204.S2.mem 0 192 8 == .load 0 704 8 &&
    loadSym w1204.S2.mem 0 248 8 == .load 0 760 8 && loadSym w1204.S2.mem 0 240 8 == .load 0 752 8 &&
    loadSym w1204.S2.mem 0 232 8 == .load 0 744 8 && loadSym w1204.S2.mem 0 224 8 == .load 0 736 8 &&
    loadSym w1204.S2.mem 1 680 8 == .bin .xor .W64 (.reg .rdx) (.reg .r14) &&
    loadSym w1204.S2.mem 1 672 8 == .bin .xor .W64 (.reg .rax) (.reg .r13) &&
    writesWithin w1204.S2 [(0, 192, 256), (1, 672, 688)] && w1204.S2.regions == [2400, 688]) = true := by
  decide +kernel

theorem w1226_ok : (csOk w1226.S0 && keeps w1226.S0 [.rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1226.S0.reg .rax == some (.bin .xor .W64 (.reg .rax) (.load 1 168 8)) &&
    w1226.S0.reg .rcx == some (.bin .add .W64 (.lit 16) (.reg .rcx)) &&
    w1226.S0.reg .rdx == some (.bin .xor .W64 (.reg .rdx) (.load 1 160 8)) &&
    w1226.S0.reg .rsp == some (.ptr 0 32) && w1226.S0.mem == [] && w1226.S0.regions == [2400, 176] &&
    keeps w1226.S1 [.rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1226.S1.reg .rax == some (.bin .xor .W64 (.reg .rax) (.load 1 168 8)) &&
    w1226.S1.reg .rbx == some (.load 0 80 8) && w1226.S1.reg .rcx == some (.bin .add .W64 (.lit 16) (.reg .rcx)) &&
    w1226.S1.reg .rdx == some (.lit 4) && w1226.S1.reg .rsi == some (.ptr 0 192) &&
    w1226.S1.reg .rdi == some (.load 0 80 8) && w1226.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w1226.S1.mem 0 24 8 == .retAddr &&
    loadSym w1226.S1.mem 0 200 8 == .bin .xor .W64 (.reg .rax) (.load 1 168 8) &&
    loadSym w1226.S1.mem 0 192 8 == .bin .xor .W64 (.reg .rdx) (.load 1 160 8) &&
    writesWithin w1226.S1 [(0, 24, 32), (0, 192, 208)] && w1226.S1.regions == [2400, 176]) = true := by
  decide +kernel

theorem w1240_ok : (csOk w1240.S0 && keeps w1240.S0 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11] &&
    w1240.S0.reg .rsi == some (.lit 0) && w1240.S0.reg .rdi == some (.reg .rbx) &&
    w1240.S0.reg .rsp == some (.ptr 0 24) && loadSym w1240.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1240.S0 [(0, 24, 32)] && w1240.S0.regions == [2400]) = true := by
  decide +kernel

theorem w1243_ok : (csOk w1243.S0 && keeps w1243.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w1243.S0.reg .rdi == some (.reg .rbx) && w1243.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w1243.S0.mem 0 24 8 == .retAddr && writesWithin w1243.S0 [(0, 24, 32)] &&
    w1243.S0.regions == [2400]) = true := by
  decide +kernel

end

end X86.Pilot.LeafBalanceW7
