module

public import X86.Spec.Kit
public import X86.Code.F.Leaf_prove_balance
public meta import X86.Code.F.Leaf_prove_balance
public meta import X86.Sym

/-!
# `prove_balance`: walks `w0`, `w10`, `w22`, `w67`, `w71`, `w73`, `w79`, `w97`, `w140`, `w153`, `w172`, `w200`

Walk `wI` starts at directive `I` of `Leaf_prove_balance`; the cuts are the loop heads, the frame's restores
and a join (`scripts/walkgen.py`). Region 0 is the frame (aligned to 32 bytes, its base 32 below RSP), or the
pushes and the return address in the entry and exit walks; further regions are the aliases each walk needs.
Each `wI_ok` decides the walk's leaves: registers, writes, regions.
-/

namespace X86.Pilot.LeafBalanceW1

open X86.Sym X86.Code.F.Leaf_prove_balance

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry. -/
def S0 : SState := init [56] [(.rsp, .ptr 0 48)]
/-- Walk `w10` from directive 10, `movq %r8, 48(%rsp)`. -/
def S10 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w22` from directive 22, `movq 16(%r14), %rax`. -/
def S22 : SState := (init [2400] [(.r14, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w67` from directive 67, `leaq 1064(%rsp), %rdi`. -/
def S67 : SState := (init [2400] [(.r14, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w71` from directive 71, `movq %rbx, %rdi`. -/
def S71 : SState := (init [2400] [(.r14, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w73` from directive 73, `movq %rax, 8(%rsp)`. -/
def S73 : SState := (init [2400] [(.r14, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w79` from directive 79, `cmpq $0, 16(%r12)`; regions 1 at `.load 0 1232 8`, 2 at `.load 0 56 8`. -/
def S79 : SState := (((init [2400, 16, 16] [(.r12, .ptr 0 1224), (.r14, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0
    5).withAlias (.load 0 1232 8) 1 0).withAlias (.load 0 56 8) 2 0
/-- Walk `w97` from directive 97, `movq 1120(%rsp), %rcx`; regions 1 at `.reg .r14`. -/
def S97 : SState := ((init [2400, 48] [(.r12, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r14) 1
    0
/-- Walk `w140` from directive 140, `.LLeaf_prove_balance_5:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin .mul
.W64 (.reg .rbx) (.lit 8))`. -/
def S140 : SState := ((init [2400, 680] [(.r12, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add
    .W64 (.ptr 0 32) (.bin .mul .W64 (.reg .rbx) (.lit 8))) 1 0
/-- Walk `w153` from directive 153, `.LLeaf_prove_balance_7:`; regions 1 at `.reg .r15`, 2 at `.load 1 0 8`, 3 at
`.load 2 56 8`. -/
def S153 : SState := ((((init [2400, 8, 88, 72] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r15) 1
    0).withAlias (.load 1 0 8) 2 0).withAlias (.load 2 56 8) 3 0
/-- Walk `w172` from directive 172, `.LLeaf_prove_balance_11:`; regions 1 at `.reg .rcx`, 2 at `.reg .r14`. -/
def S172 : SState := (((init [2400, 8, 88] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rcx) 1 0).withAlias
    (.reg .r14) 2 0
/-- Walk `w200` from directive 200, `movq %rbx, %rcx`; regions 1 at `.reg .r14`. -/
def S200 : SState := ((init [2400, 88] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r14) 1 0

sym_walk w0 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 0 S0
sym_walk w10 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 10 S10
sym_walk w22 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 22 S22
sym_walk w67 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 67 S67
sym_walk w71 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 71 S71
sym_walk w73 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 73 S73
sym_walk w79 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 79 S79
sym_walk w97 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 97 S97
sym_walk w140 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 140 S140
sym_walk w153 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 153 S153
sym_walk w172 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 172 S172
sym_walk w200 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 200 S200

theorem w0_ok : (keeps w0.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w0.S0.reg .rbp == some (.ptr 0 40) &&
    w0.S0.reg .rsp == some (.bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 2368)) &&
    loadSym w0.S0.mem 0 0 8 == .reg .rbx && loadSym w0.S0.mem 0 8 8 == .reg .r12 &&
    loadSym w0.S0.mem 0 16 8 == .reg .r13 && loadSym w0.S0.mem 0 24 8 == .reg .r14 &&
    loadSym w0.S0.mem 0 32 8 == .reg .r15 && loadSym w0.S0.mem 0 40 8 == .reg .rbp &&
    writesWithin w0.S0 [(0, 0, 48)] && w0.S0.regions == [56]) = true := by
  decide +kernel

theorem w10_ok : (csOk w10.S0 && keeps w10.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w10.S0.reg .rax == some (.bin .sub .W64 (.reg .rcx) (.lit 16)) && w10.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w10.S0.mem 0 184 8 == .bin .sub .W64 (.reg .rcx) (.lit 16) && loadSym w10.S0.mem 0 160 8 == .reg .rcx &&
    loadSym w10.S0.mem 0 176 8 == .reg .rdx && loadSym w10.S0.mem 0 80 8 == .reg .r8 &&
    writesWithin w10.S0 [(0, 80, 88), (0, 160, 168), (0, 176, 192)] && w10.S0.regions == [2400] &&
    keeps w10.S1 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w10.S1.reg .rax == some (.bin .sub .W64 (.reg .rcx) (.lit 16)) && w10.S1.reg .rbx == some (.reg .rdi) &&
    w10.S1.reg .rdi == some (.ptr 0 704) && w10.S1.reg .rsp == some (.ptr 0 24) &&
    w10.S1.reg .r14 == some (.ptr 0 704) && w10.S1.reg .r15 == some (.reg .rsi) &&
    loadSym w10.S1.mem 0 24 8 == .retAddr && loadSym w10.S1.mem 0 184 8 == .bin .sub .W64 (.reg .rcx) (.lit 16) &&
    loadSym w10.S1.mem 0 160 8 == .reg .rcx && loadSym w10.S1.mem 0 176 8 == .reg .rdx &&
    loadSym w10.S1.mem 0 80 8 == .reg .r8 &&
    writesWithin w10.S1 [(0, 24, 32), (0, 80, 88), (0, 160, 168), (0, 176, 192)] &&
    w10.S1.regions == [2400]) = true := by
  decide +kernel

theorem w22_ok : (keeps w22.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w22.S0.reg .rax == some (.load 0 784 8) && w22.S0.reg .rsp == some (.ptr 0 32) &&
    w22.S0.reg .r13 == some (.load 0 728 8) && w22.S0.reg .r14 == some (.ptr 0 704) &&
    loadSym w22.S0.mem 0 1216 8 == .load 0 784 8 && loadSym w22.S0.mem 0 1208 8 == .load 0 776 8 &&
    loadSym w22.S0.mem 0 1200 8 == .load 0 768 8 && loadSym w22.S0.mem 0 1184 8 == .load 0 752 8 &&
    loadSym w22.S0.mem 0 1176 8 == .load 0 744 8 && loadSym w22.S0.mem 0 1168 8 == .load 0 736 8 &&
    loadSym w22.S0.mem 0 1144 8 == .load 0 712 8 && loadSym w22.S0.mem 0 1136 8 == .load 0 704 8 &&
    loadSym w22.S0.mem 0 1152 8 == .load 0 720 8 &&
    writesWithin w22.S0 [(0, 1136, 1160), (0, 1168, 1192), (0, 1200, 1224)] && w22.S0.regions == [2400] &&
    keeps w22.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w22.S1.reg .rax == some (.load 0 784 8) && w22.S1.reg .rsp == some (.ptr 0 32) &&
    w22.S1.reg .r13 == some (.load 0 728 8) && w22.S1.reg .r14 == some (.ptr 0 704) &&
    loadSym w22.S1.mem 0 56 8 == .reg .r15 && loadSym w22.S1.mem 0 1216 8 == .load 0 784 8 &&
    loadSym w22.S1.mem 0 1208 8 == .load 0 776 8 && loadSym w22.S1.mem 0 1200 8 == .load 0 768 8 &&
    loadSym w22.S1.mem 0 1184 8 == .load 0 752 8 && loadSym w22.S1.mem 0 1176 8 == .load 0 744 8 &&
    loadSym w22.S1.mem 0 1168 8 == .load 0 736 8 && loadSym w22.S1.mem 0 1144 8 == .load 0 712 8 &&
    loadSym w22.S1.mem 0 1136 8 == .load 0 704 8 && loadSym w22.S1.mem 0 1152 8 == .load 0 720 8 &&
    writesWithin w22.S1 [(0, 56, 64), (0, 1136, 1160), (0, 1168, 1192), (0, 1200, 1224)] &&
    w22.S1.regions == [2400] && keeps w22.S2 [.rbp, .r9, .r10, .r11, .r12, .r15] &&
    w22.S2.reg .rax == some (.bin .and .W32 (.un .trunc .W32 (.load 0 728 8)) (.lit 127)) &&
    w22.S2.reg .rbx == some (.load 0 80 8) && w22.S2.reg .rdi == some (.load 0 80 8) &&
    w22.S2.reg .rsp == some (.ptr 0 24) && w22.S2.reg .r13 == some (.load 0 728 8) &&
    w22.S2.reg .r14 == some (.ptr 0 704) && loadSym w22.S2.mem 0 24 8 == .retAddr &&
    loadSym w22.S2.mem 0 656 8 == .reg .rbx && loadSym w22.S2.mem 0 56 8 == .reg .r15 &&
    loadSym w22.S2.mem 0 1216 8 == .load 0 784 8 && loadSym w22.S2.mem 0 1208 8 == .load 0 776 8 &&
    loadSym w22.S2.mem 0 1200 8 == .load 0 768 8 && loadSym w22.S2.mem 0 1184 8 == .load 0 752 8 &&
    loadSym w22.S2.mem 0 1176 8 == .load 0 744 8 && loadSym w22.S2.mem 0 1168 8 == .load 0 736 8 &&
    loadSym w22.S2.mem 0 1144 8 == .load 0 712 8 && loadSym w22.S2.mem 0 1136 8 == .load 0 704 8 &&
    loadSym w22.S2.mem 0 1152 8 == .load 0 720 8 &&
writesWithin w22.S2 [(0, 24, 32), (0, 56, 64), (0, 656, 664), (0, 1136, 1160), (0, 1168, 1192), (0, 1200, 1224)] &&
    w22.S2.regions == [2400]) = true := by
  decide +kernel

theorem w67_ok : (keeps w67.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w67.S0.reg .rdx == some (.lit 16) && w67.S0.reg .rsi == some (.reg .rbx) &&
    w67.S0.reg .rdi == some (.ptr 0 1096) && w67.S0.reg .rsp == some (.ptr 0 24) &&
    w67.S0.reg .r14 == some (.ptr 0 704) && loadSym w67.S0.mem 0 24 8 == .retAddr &&
    writesWithin w67.S0 [(0, 24, 32)] && w67.S0.regions == [2400]) = true := by
  decide +kernel

theorem w71_ok : (keeps w71.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w71.S0.reg .rdi == some (.reg .rbx) && w71.S0.reg .rsp == some (.ptr 0 24) &&
    w71.S0.reg .r14 == some (.ptr 0 704) && loadSym w71.S0.mem 0 24 8 == .retAddr &&
    writesWithin w71.S0 [(0, 24, 32)] && w71.S0.regions == [2400]) = true := by
  decide +kernel

theorem w73_ok : (keeps w73.S0 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w73.S0.reg .rsi == some (.lit 16) && w73.S0.reg .rdi == some (.ptr 0 1224) &&
    w73.S0.reg .rsp == some (.ptr 0 24) && w73.S0.reg .r12 == some (.ptr 0 1224) &&
    w73.S0.reg .r14 == some (.ptr 0 704) && w73.S0.reg .r15 == some (.reg .rdx) &&
    loadSym w73.S0.mem 0 24 8 == .retAddr && loadSym w73.S0.mem 0 40 8 == .reg .rax &&
    writesWithin w73.S0 [(0, 24, 32), (0, 40, 48)] && w73.S0.regions == [2400]) = true := by
  decide +kernel

theorem w79_ok : (keeps w79.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w79.S0.reg .rsp == some (.ptr 0 32) && w79.S0.reg .r12 == some (.ptr 0 1224) &&
    w79.S0.reg .r14 == some (.ptr 0 704) && w79.S0.mem == [] && w79.S0.regions == [2400, 16, 16] &&
    keeps w79.S1 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] && w79.S1.reg .rax == some (.load 0 1232 8) &&
    w79.S1.reg .rbx == some (.lit 0) && w79.S1.reg .rdx == some (.load 0 1112 8) &&
    w79.S1.reg .rsi == some (.load 0 1104 8) && w79.S1.reg .rdi == some (.ptr 0 704) &&
    w79.S1.reg .rsp == some (.ptr 0 24) && w79.S1.reg .r12 == some (.ptr 0 704) &&
    w79.S1.reg .r14 == some (.load 0 56 8) && loadSym w79.S1.mem 0 24 8 == .retAddr &&
    loadSym w79.S1.mem 0 152 8 == .load 2 8 8 && loadSym w79.S1.mem 0 144 8 == .load 2 0 8 &&
    loadSym w79.S1.mem 1 8 8 == .lit 0 && loadSym w79.S1.mem 1 0 8 == .lit 1 &&
    loadSym w79.S1.mem 0 400 8 == .bin .add .W64 (.load 0 176 8) (.bin .shl .W64 (.load 0 184 8) (.lit 4)) &&
    writesWithin w79.S1 [(0, 24, 32), (0, 144, 160), (0, 400, 408), (1, 0, 16)] &&
    w79.S1.regions == [2400, 16, 16]) = true := by
  decide +kernel

theorem w97_ok : (keeps w97.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w97.S0.reg .rax == some (.ptr 0 2112) && w97.S0.reg .rcx == some (.load 0 40 8) &&
    w97.S0.reg .rsp == some (.ptr 0 32) && w97.S0.reg .r12 == some (.ptr 0 704) &&
    loadSym w97.S0.mem 0 712 8 == .lit 0 && loadSym w97.S0.mem 0 704 8 == .lit 0 &&
    loadSym w97.S0.mem 0 720 8 == .reg .rbx && loadSym w97.S0.mem 0 2368 8 == .lit 0 &&
    loadSym w97.S0.mem 0 2360 8 == .lit 0 && loadSym w97.S0.mem 0 2352 8 == .load 1 40 8 &&
    loadSym w97.S0.mem 0 2344 8 == .load 1 32 8 && loadSym w97.S0.mem 0 2312 8 == .reg .r13 &&
    loadSym w97.S0.mem 0 2280 8 == .reg .r15 && loadSym w97.S0.mem 0 2272 8 == .load 0 40 8 &&
    loadSym w97.S0.mem 0 2264 8 == .load 1 24 8 && loadSym w97.S0.mem 0 2256 8 == .load 1 16 8 &&
    loadSym w97.S0.mem 0 2224 8 == .reg .r13 && loadSym w97.S0.mem 0 2192 8 == .reg .r15 &&
    loadSym w97.S0.mem 0 2184 8 == .load 0 40 8 && loadSym w97.S0.mem 0 2176 8 == .load 0 152 8 &&
    loadSym w97.S0.mem 0 2168 8 == .load 0 144 8 && loadSym w97.S0.mem 0 2152 8 == .load 0 712 8 &&
    loadSym w97.S0.mem 0 2144 8 == .load 0 704 8 && loadSym w97.S0.mem 0 2160 8 == .load 0 720 8 &&
    loadSym w97.S0.mem 0 2136 8 == .reg .r13 && loadSym w97.S0.mem 0 2304 8 == .load 0 1216 8 &&
    loadSym w97.S0.mem 0 2296 8 == .load 0 1208 8 && loadSym w97.S0.mem 0 2288 8 == .load 0 1200 8 &&
    loadSym w97.S0.mem 0 2336 8 == .load 0 1240 8 && loadSym w97.S0.mem 0 2328 8 == .load 0 1232 8 &&
    loadSym w97.S0.mem 0 2320 8 == .load 0 1224 8 && loadSym w97.S0.mem 0 2248 8 == .load 0 1112 8 &&
    loadSym w97.S0.mem 0 2240 8 == .load 0 1104 8 && loadSym w97.S0.mem 0 2232 8 == .load 0 1096 8 &&
    loadSym w97.S0.mem 0 2216 8 == .load 0 1184 8 && loadSym w97.S0.mem 0 2208 8 == .load 0 1176 8 &&
    loadSym w97.S0.mem 0 2200 8 == .load 0 1168 8 && loadSym w97.S0.mem 0 2120 8 == .load 0 1144 8 &&
    loadSym w97.S0.mem 0 2112 8 == .load 0 1136 8 && loadSym w97.S0.mem 0 2128 8 == .load 0 1152 8 &&
    writesWithin w97.S0 [(0, 704, 728), (0, 2112, 2376)] && w97.S0.regions == [2400, 48]) = true := by
  decide +kernel

theorem w140_ok : (keeps w140.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w140.S0.reg .rax == some (.bin .add .W64 (.lit 88) (.reg .rax)) &&
    w140.S0.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) && w140.S0.reg .rsp == some (.ptr 0 32) &&
    w140.S0.reg .r12 == some (.ptr 0 704) && loadSym w140.S0.mem 1 672 8 == .reg .rax &&
    writesWithin w140.S0 [(1, 672, 680)] && w140.S0.regions == [2400, 680] &&
    keeps w140.S1 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w140.S1.reg .rax == some (.load 0 720 8) && w140.S1.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w140.S1.reg .rsp == some (.ptr 0 32) && w140.S1.reg .r12 == some (.lit 0) && w140.S1.reg .r13 == some (.lit 0) &&
    w140.S1.reg .r15 == some (.ptr 0 1440) && loadSym w140.S1.mem 0 1448 8 == .load 0 712 8 &&
    loadSym w140.S1.mem 0 1440 8 == .load 0 704 8 && loadSym w140.S1.mem 0 1456 8 == .load 0 720 8 &&
    loadSym w140.S1.mem 1 672 8 == .reg .rax && writesWithin w140.S1 [(0, 1440, 1464), (1, 672, 680)] &&
    w140.S1.regions == [2400, 680]) = true := by
  decide +kernel

theorem w153_ok : (keeps w153.S0 [.rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w153.S0.reg .rax == some (.bin .merge .W8 (.bin .shr .W64 (.load 2 64 8) (.lit 58)) (.ite (.not (.cmp .eq .W64 (.bin
      .shr .W64 (.load 2 64 8) (.lit 58)) (.lit 0))) (.lit 1) (.lit 0))) &&
    w153.S0.reg .rbx == some (.load 2 64 8) && w153.S0.reg .rdx == some (.load 2 56 8) &&
    w153.S0.reg .rdi == some (.bin .shl .W64 (.load 2 64 8) (.lit 6)) && w153.S0.reg .rsp == some (.ptr 0 32) &&
    w153.S0.reg .r13 == some (.lit 0) && w153.S0.reg .r14 == some (.load 1 0 8) &&
    loadSym w153.S0.mem 0 128 8 == .load 2 56 8 && loadSym w153.S0.mem 0 120 8 == .reg .r13 &&
    writesWithin w153.S0 [(0, 120, 136)] && w153.S0.regions == [2400, 8, 88, 72] &&
    keeps w153.S1 [.rsi, .rbp, .r8, .r9, .r10, .r11, .r12] && w153.S1.reg .rax == some (.lit 8) &&
    w153.S1.reg .rbx == some (.lit 0) && w153.S1.reg .rcx == some (.load 2 80 8) &&
    w153.S1.reg .rdx == some (.ite (.cmp .ult .W64 (.load 2 64 8) (.load 2 16 8)) (.load 2 64 8) (.load 2 16 8)) &&
    w153.S1.reg .rdi == some (.bin .shl .W64 (.load 2 64 8) (.lit 6)) && w153.S1.reg .rsp == some (.ptr 0 32) &&
    w153.S1.reg .r13 == some (.lit 0) && w153.S1.reg .r14 == some (.load 1 0 8) &&
    w153.S1.reg .r15 == some (.bin .add .W64 (.lit 8) (.reg .r15)) &&
    loadSym w153.S1.mem 0 48 8 == .ite (.cmp .ult .W64 (.load 2 64 8) (.load 2 16 8)) (.load 2 64 8) (.load 2 16 8) &&
    loadSym w153.S1.mem 0 40 8 == .lit 0 && loadSym w153.S1.mem 0 96 8 == .load 2 80 8 &&
    loadSym w153.S1.mem 0 72 8 == .load 2 72 8 && loadSym w153.S1.mem 0 88 8 == .load 2 48 8 &&
    loadSym w153.S1.mem 0 64 8 == .load 2 40 8 && loadSym w153.S1.mem 0 144 8 == .load 2 8 8 &&
    loadSym w153.S1.mem 0 208 8 == .reg .r12 && loadSym w153.S1.mem 0 200 8 == .lit 8 &&
    loadSym w153.S1.mem 0 192 8 == .reg .r12 && loadSym w153.S1.mem 0 1264 8 == .reg .r12 &&
    loadSym w153.S1.mem 0 1256 8 == .lit 8 && loadSym w153.S1.mem 0 1248 8 == .lit 0 &&
    loadSym w153.S1.mem 0 112 8 == .bin .add .W64 (.lit 8) (.reg .r15) && loadSym w153.S1.mem 0 136 8 == .lit 8 &&
    loadSym w153.S1.mem 0 128 8 == .load 2 56 8 && loadSym w153.S1.mem 0 120 8 == .reg .r13 &&
    writesWithin w153.S1 [(0, 40, 56), (0, 64, 80), (0, 88, 104), (0, 112, 152), (0, 192, 216), (0, 1248, 1272)] &&
    w153.S1.regions == [2400, 8, 88, 72] && keeps w153.S2 [.rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w153.S2.reg .rax == some (.lit 8) && w153.S2.reg .rbx == some (.load 2 64 8) &&
    w153.S2.reg .rdx == some (.load 2 56 8) && w153.S2.reg .rsi == some (.lit 8) &&
    w153.S2.reg .rdi == some (.bin .shl .W64 (.load 2 64 8) (.lit 6)) && w153.S2.reg .rsp == some (.ptr 0 24) &&
    w153.S2.reg .r13 == some (.lit 0) && w153.S2.reg .r14 == some (.load 1 0 8) &&
    loadSym w153.S2.mem 0 24 8 == .retAddr && loadSym w153.S2.mem 0 136 8 == .lit 8 &&
    loadSym w153.S2.mem 0 128 8 == .load 2 56 8 && loadSym w153.S2.mem 0 120 8 == .reg .r13 &&
    writesWithin w153.S2 [(0, 24, 32), (0, 120, 144)] && w153.S2.regions == [2400, 8, 88, 72] &&
    keeps w153.S3 [.rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w153.S3.reg .rax == some (.bin .merge .W8 (.bin .shr .W64 (.load 2 64 8) (.lit 58)) (.ite (.not (.cmp .eq .W64 (.bin
      .shr .W64 (.load 2 64 8) (.lit 58)) (.lit 0))) (.lit 1) (.lit 0))) &&
    w153.S3.reg .rbx == some (.load 2 64 8) && w153.S3.reg .rdx == some (.load 2 56 8) &&
    w153.S3.reg .rdi == some (.bin .shl .W64 (.load 2 64 8) (.lit 6)) && w153.S3.reg .rsp == some (.ptr 0 32) &&
    w153.S3.reg .r13 == some (.load 3 64 8) && w153.S3.reg .r14 == some (.load 1 0 8) &&
    loadSym w153.S3.mem 0 128 8 == .load 2 56 8 && loadSym w153.S3.mem 0 120 8 == .reg .r13 &&
    writesWithin w153.S3 [(0, 120, 136)] && w153.S3.regions == [2400, 8, 88, 72] &&
    keeps w153.S4 [.rsi, .rbp, .r8, .r9, .r10, .r11, .r12] && w153.S4.reg .rax == some (.lit 8) &&
    w153.S4.reg .rbx == some (.lit 0) && w153.S4.reg .rcx == some (.load 2 80 8) &&
    w153.S4.reg .rdx == some (.ite (.cmp .ult .W64 (.load 2 64 8) (.load 2 16 8)) (.load 2 64 8) (.load 2 16 8)) &&
    w153.S4.reg .rdi == some (.bin .shl .W64 (.load 2 64 8) (.lit 6)) && w153.S4.reg .rsp == some (.ptr 0 32) &&
    w153.S4.reg .r13 == some (.load 3 64 8) && w153.S4.reg .r14 == some (.load 1 0 8) &&
    w153.S4.reg .r15 == some (.bin .add .W64 (.lit 8) (.reg .r15)) &&
    loadSym w153.S4.mem 0 48 8 == .ite (.cmp .ult .W64 (.load 2 64 8) (.load 2 16 8)) (.load 2 64 8) (.load 2 16 8) &&
    loadSym w153.S4.mem 0 40 8 == .lit 0 && loadSym w153.S4.mem 0 96 8 == .load 2 80 8 &&
    loadSym w153.S4.mem 0 72 8 == .load 2 72 8 && loadSym w153.S4.mem 0 88 8 == .load 2 48 8 &&
    loadSym w153.S4.mem 0 64 8 == .load 2 40 8 && loadSym w153.S4.mem 0 144 8 == .load 2 8 8 &&
    loadSym w153.S4.mem 0 208 8 == .reg .r12 && loadSym w153.S4.mem 0 200 8 == .lit 8 &&
    loadSym w153.S4.mem 0 192 8 == .reg .r12 && loadSym w153.S4.mem 0 1264 8 == .reg .r12 &&
    loadSym w153.S4.mem 0 1256 8 == .lit 8 && loadSym w153.S4.mem 0 1248 8 == .lit 0 &&
    loadSym w153.S4.mem 0 112 8 == .bin .add .W64 (.lit 8) (.reg .r15) && loadSym w153.S4.mem 0 136 8 == .lit 8 &&
    loadSym w153.S4.mem 0 128 8 == .load 2 56 8 && loadSym w153.S4.mem 0 120 8 == .reg .r13 &&
    writesWithin w153.S4 [(0, 40, 56), (0, 64, 80), (0, 88, 104), (0, 112, 152), (0, 192, 216), (0, 1248, 1272)] &&
    w153.S4.regions == [2400, 8, 88, 72] && keeps w153.S5 [.rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w153.S5.reg .rax == some (.lit 8) && w153.S5.reg .rbx == some (.load 2 64 8) &&
    w153.S5.reg .rdx == some (.load 2 56 8) && w153.S5.reg .rsi == some (.lit 8) &&
    w153.S5.reg .rdi == some (.bin .shl .W64 (.load 2 64 8) (.lit 6)) && w153.S5.reg .rsp == some (.ptr 0 24) &&
    w153.S5.reg .r13 == some (.load 3 64 8) && w153.S5.reg .r14 == some (.load 1 0 8) &&
    loadSym w153.S5.mem 0 24 8 == .retAddr && loadSym w153.S5.mem 0 136 8 == .lit 8 &&
    loadSym w153.S5.mem 0 128 8 == .load 2 56 8 && loadSym w153.S5.mem 0 120 8 == .reg .r13 &&
    writesWithin w153.S5 [(0, 24, 32), (0, 120, 144)] && w153.S5.regions == [2400, 8, 88, 72] &&
    keeps w153.S6 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] && w153.S6.reg .rbx == some (.load 2 64 8) &&
    w153.S6.reg .rcx == some (.bin .add .W64 (.load 2 56 8) (.lit 144)) && w153.S6.reg .rdx == some (.load 2 56 8) &&
    w153.S6.reg .rsp == some (.ptr 0 32) && w153.S6.reg .r13 == some (.load 3 64 8) &&
    w153.S6.reg .r14 == some (.load 1 0 8) && loadSym w153.S6.mem 0 128 8 == .load 2 56 8 &&
    loadSym w153.S6.mem 0 120 8 == .reg .r13 && writesWithin w153.S6 [(0, 120, 136)] &&
    w153.S6.regions == [2400, 8, 88, 72]) = true := by
  decide +kernel

theorem w172_ok : (keeps w172.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w172.S0.reg .rax == some (.bin .sub .W64 (.reg .rax) (.lit 1)) &&
    w172.S0.reg .rcx == some (.bin .add .W64 (.lit 80) (.reg .rcx)) && w172.S0.reg .rdx == some (.reg .r13) &&
    w172.S0.reg .rsp == some (.ptr 0 32) &&
    w172.S0.reg .r13 == some (.ite (.and (.not (.cmp .ult .W64 (.reg .r13) (.load 1 0 8))) (.not (.cmp .eq .W64 (.reg
      .r13) (.load 1 0 8)))) (.reg .r13) (.load 1 0 8)) && w172.S0.mem == [] && w172.S0.regions == [2400, 8, 88] &&
    keeps w172.S1 [.rbx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w172.S1.reg .rax == some (.bin .merge .W8 (.bin .shr .W64 (.reg .rbx) (.lit 58)) (.ite (.not (.cmp .eq .W64 (.bin
      .shr
      .W64 (.reg .rbx) (.lit 58)) (.lit 0))) (.lit 1) (.lit 0))) && w172.S1.reg .rdx == some (.reg .r13) &&
    w172.S1.reg .rdi == some (.bin .shl .W64 (.reg .rbx) (.lit 6)) && w172.S1.reg .rsp == some (.ptr 0 32) &&
    w172.S1.reg .r13 == some (.ite (.and (.not (.cmp .ult .W64 (.reg .r13) (.load 1 0 8))) (.not (.cmp .eq .W64 (.reg
      .r13) (.load 1 0 8)))) (.reg .r13) (.load 1 0 8)) && w172.S1.mem == [] && w172.S1.regions == [2400, 8, 88] &&
    keeps w172.S2 [.rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] && w172.S2.reg .rax == some (.lit 8) &&
    w172.S2.reg .rbx == some (.lit 0) && w172.S2.reg .rcx == some (.load 2 80 8) &&
    w172.S2.reg .rdx == some (.ite (.cmp .ult .W64 (.reg .rbx) (.load 2 16 8)) (.reg .rbx) (.load 2 16 8)) &&
    w172.S2.reg .rdi == some (.bin .shl .W64 (.reg .rbx) (.lit 6)) && w172.S2.reg .rsp == some (.ptr 0 32) &&
    w172.S2.reg .r13 == some (.ite (.and (.not (.cmp .ult .W64 (.reg .r13) (.load 1 0 8))) (.not (.cmp .eq .W64 (.reg
      .r13) (.load 1 0 8)))) (.reg .r13) (.load 1 0 8)) &&
    w172.S2.reg .r15 == some (.bin .add .W64 (.lit 8) (.reg .r15)) &&
    loadSym w172.S2.mem 0 48 8 == .ite (.cmp .ult .W64 (.reg .rbx) (.load 2 16 8)) (.reg .rbx) (.load 2 16 8) &&
    loadSym w172.S2.mem 0 40 8 == .lit 0 && loadSym w172.S2.mem 0 96 8 == .load 2 80 8 &&
    loadSym w172.S2.mem 0 72 8 == .load 2 72 8 && loadSym w172.S2.mem 0 88 8 == .load 2 48 8 &&
    loadSym w172.S2.mem 0 64 8 == .load 2 40 8 && loadSym w172.S2.mem 0 144 8 == .load 2 8 8 &&
    loadSym w172.S2.mem 0 208 8 == .reg .r12 && loadSym w172.S2.mem 0 200 8 == .lit 8 &&
    loadSym w172.S2.mem 0 192 8 == .reg .r12 && loadSym w172.S2.mem 0 1264 8 == .reg .r12 &&
    loadSym w172.S2.mem 0 1256 8 == .lit 8 && loadSym w172.S2.mem 0 1248 8 == .lit 0 &&
    loadSym w172.S2.mem 0 112 8 == .bin .add .W64 (.lit 8) (.reg .r15) && loadSym w172.S2.mem 0 136 8 == .lit 8 &&
writesWithin w172.S2 [(0, 40, 56), (0, 64, 80), (0, 88, 104), (0, 112, 120), (0, 136, 152), (0, 192, 216), (0, 1248,
      1272)] && w172.S2.regions == [2400, 8, 88] &&
    keeps w172.S3 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w172.S3.reg .rax == some (.lit 8) &&
    w172.S3.reg .rdx == some (.reg .r13) && w172.S3.reg .rsi == some (.lit 8) &&
    w172.S3.reg .rdi == some (.bin .shl .W64 (.reg .rbx) (.lit 6)) && w172.S3.reg .rsp == some (.ptr 0 24) &&
    w172.S3.reg .r13 == some (.ite (.and (.not (.cmp .ult .W64 (.reg .r13) (.load 1 0 8))) (.not (.cmp .eq .W64 (.reg
      .r13) (.load 1 0 8)))) (.reg .r13) (.load 1 0 8)) && loadSym w172.S3.mem 0 24 8 == .retAddr &&
    loadSym w172.S3.mem 0 136 8 == .lit 8 && writesWithin w172.S3 [(0, 24, 32), (0, 136, 144)] &&
    w172.S3.regions == [2400, 8, 88]) = true := by
  decide +kernel

theorem w200_ok : (csOk w200.S0 && keeps w200.S0 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w200.S0.reg .rcx == some (.reg .rbx) && w200.S0.reg .rsp == some (.ptr 0 32) && w200.S0.mem == [] &&
    w200.S0.regions == [2400, 88] &&
    keeps w200.S1 [.rax, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w200.S1.reg .rbx == some (.lit 0) && w200.S1.reg .rcx == some (.load 1 80 8) &&
    w200.S1.reg .rdx == some (.ite (.cmp .ult .W64 (.reg .rbx) (.load 1 16 8)) (.reg .rbx) (.load 1 16 8)) &&
    w200.S1.reg .rsp == some (.ptr 0 32) && w200.S1.reg .r15 == some (.bin .add .W64 (.lit 8) (.reg .r15)) &&
    loadSym w200.S1.mem 0 48 8 == .ite (.cmp .ult .W64 (.reg .rbx) (.load 1 16 8)) (.reg .rbx) (.load 1 16 8) &&
    loadSym w200.S1.mem 0 40 8 == .lit 0 && loadSym w200.S1.mem 0 96 8 == .load 1 80 8 &&
    loadSym w200.S1.mem 0 72 8 == .load 1 72 8 && loadSym w200.S1.mem 0 88 8 == .load 1 48 8 &&
    loadSym w200.S1.mem 0 64 8 == .load 1 40 8 && loadSym w200.S1.mem 0 144 8 == .load 1 8 8 &&
    loadSym w200.S1.mem 0 208 8 == .reg .r12 && loadSym w200.S1.mem 0 200 8 == .lit 8 &&
    loadSym w200.S1.mem 0 192 8 == .reg .r12 && loadSym w200.S1.mem 0 1264 8 == .reg .r12 &&
    loadSym w200.S1.mem 0 1256 8 == .reg .rax && loadSym w200.S1.mem 0 1248 8 == .reg .rbx &&
    loadSym w200.S1.mem 0 112 8 == .bin .add .W64 (.lit 8) (.reg .r15) &&
writesWithin w200.S1 [(0, 40, 56), (0, 64, 80), (0, 88, 104), (0, 112, 120), (0, 144, 152), (0, 192, 216), (0, 1248,
      1272)] && w200.S1.regions == [2400, 88]) = true := by
  decide +kernel

end

end X86.Pilot.LeafBalanceW1
