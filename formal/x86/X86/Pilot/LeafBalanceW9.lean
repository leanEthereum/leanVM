module

public import X86.Spec.Kit
public import X86.Code.F.Leaf_prove_balance
public meta import X86.Code.F.Leaf_prove_balance
public meta import X86.Sym

/-!
# `prove_balance`: walks `w1334`, `w1339`, `w1352`, `w1359`, `w1369`, `w1377`, `w1383`, `w1385`, `w1389`, `w1396`,
`w1410`, `w1416`

Walk `wI` starts at directive `I` of `Leaf_prove_balance`; the cuts are the loop heads, the frame's restores
and a join (`scripts/walkgen.py`). Region 0 is the frame (aligned to 32 bytes, its base 32 below RSP), or the
pushes and the return address in the entry and exit walks; further regions are the aliases each walk needs.
Each `wI_ok` decides the walk's leaves: registers, writes, regions.
-/

namespace X86.Pilot.LeafBalanceW9

open X86.Sym X86.Code.F.Leaf_prove_balance

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w1334` from directive 1334, `vxorps %xmm0, %xmm0, %xmm0`. -/
def S1334 : SState := (init [2400] [(.r13, .ptr 0 192), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1339` from directive 1339, `.LLeaf_prove_balance_157:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin
.mul .W64 (.reg .rcx) (.lit 8))`. -/
def S1339 : SState := ((init [2400, 680] [(.r13, .ptr 0 192), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add
    .W64 (.ptr 0 32) (.bin .mul .W64 (.reg .rcx) (.lit 8))) 1 0
/-- Walk `w1352` from directive 1352, `.LLeaf_prove_balance_159:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin
.mul .W64 (.reg .r12) (.lit 8))`, 2 at `.load 1 1216 8`. -/
def S1352 : SState := (((init [2400, 1224, 24] [(.r13, .ptr 0 192), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin
    .add .W64 (.ptr 0 32) (.bin .mul .W64 (.reg .r12) (.lit 8))) 1 0).withAlias (.load 1 1216 8) 2 0
/-- Walk `w1359` from directive 1359, `incq %r12`. -/
def S1359 : SState := (init [2400] [(.r13, .ptr 0 192), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1369` from directive 1369, `movq 1568(%rsp), %r13`. -/
def S1369 : SState := (init [2400] [(.r13, .ptr 0 192), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1377` from directive 1377, `.LLeaf_prove_balance_162:`. -/
def S1377 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1383` from directive 1383, `.LLeaf_prove_balance_164:`. -/
def S1383 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1385` from directive 1385, `.LLeaf_prove_balance_165:`. -/
def S1385 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1389` from directive 1389, `addq $48, %rbx`. -/
def S1389 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1396` from directive 1396, `.LLeaf_prove_balance_168:`. -/
def S1396 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1410` from directive 1410, `.LLeaf_prove_balance_94:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin
.mul .W64 (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 2))) (.lit 8))`, 2 at `.bin .add .W64
(.lit 1728) (.bin .add .W64 (.ptr 0 32) (.bin .mul .W64 (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg
.r14) (.lit 2))) (.lit 8)))`. -/
def S1410 : SState := (((init [2400, 1752, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.ptr 0
    32) (.bin .mul .W64 (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 2))) (.lit 8))) 1 0).withAlias
    (.bin .add .W64 (.lit 1728) (.bin .add .W64 (.ptr 0 32) (.bin .mul .W64 (.bin .add .W64 (.reg .r14) (.bin .mul
    .W64 (.reg .r14) (.lit 2))) (.lit 8)))) 2 0
/-- Walk `w1416` from directive 1416, `.LLeaf_prove_balance_96:`. -/
def S1416 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5

sym_walk w1334 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1334 S1334
sym_walk w1339 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1339 S1339
sym_walk w1352 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1352 S1352
sym_walk w1359 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1359 S1359
sym_walk w1369 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1369 S1369
sym_walk w1377 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1377 S1377
sym_walk w1383 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1383 S1383
sym_walk w1385 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1385 S1385
sym_walk w1389 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1389 S1389
sym_walk w1396 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1396 S1396
sym_walk w1410 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1410 S1410
sym_walk w1416 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1416 S1416

theorem w1334_ok : (keeps w1334.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1334.S0.reg .rax == some (.ptr 0 192) && w1334.S0.reg .rcx == some (.lit 0) &&
    w1334.S0.reg .rsp == some (.ptr 0 32) && w1334.S0.reg .r13 == some (.ptr 0 192) &&
    loadSym w1334.S0.mem 0 720 8 == .lit 0 && loadSym w1334.S0.mem 0 712 8 == .lit 0 &&
    loadSym w1334.S0.mem 0 704 8 == .lit 0 && writesWithin w1334.S0 [(0, 704, 728)] &&
    w1334.S0.regions == [2400]) = true := by
  decide +kernel

theorem w1339_ok : (keeps w1339.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1339.S0.reg .rax == some (.bin .add .W64 (.lit 48) (.reg .rax)) &&
    w1339.S0.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && w1339.S0.reg .rsp == some (.ptr 0 32) &&
    w1339.S0.reg .r13 == some (.ptr 0 192) && loadSym w1339.S0.mem 1 672 8 == .reg .rax &&
    writesWithin w1339.S0 [(1, 672, 680)] && w1339.S0.regions == [2400, 680] &&
    keeps w1339.S1 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r15] &&
    w1339.S1.reg .rax == some (.load 0 720 8) && w1339.S1.reg .rbx == some (.load 0 1448 8) &&
    w1339.S1.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && w1339.S1.reg .rsp == some (.ptr 0 32) &&
    w1339.S1.reg .r12 == some (.lit 0) && w1339.S1.reg .r13 == some (.ptr 0 192) &&
    w1339.S1.reg .r14 == some (.load 0 1456 8) && loadSym w1339.S1.mem 0 1264 8 == .load 0 720 8 &&
    loadSym w1339.S1.mem 0 1256 8 == .load 0 712 8 && loadSym w1339.S1.mem 0 1248 8 == .load 0 704 8 &&
    loadSym w1339.S1.mem 1 672 8 == .reg .rax && writesWithin w1339.S1 [(0, 1248, 1272), (1, 672, 680)] &&
    w1339.S1.regions == [2400, 680]) = true := by
  decide +kernel

theorem w1352_ok : (keeps w1352.S0 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1352.S0.reg .rax == some (.load 1 1216 8) && w1352.S0.reg .rcx == some (.load 2 16 8) &&
    w1352.S0.reg .rdx == some (.load 2 8 8) && w1352.S0.reg .rsi == some (.reg .r14) &&
    w1352.S0.reg .rdi == some (.reg .rbx) && w1352.S0.reg .rsp == some (.ptr 0 24) &&
    w1352.S0.reg .r13 == some (.ptr 0 192) && loadSym w1352.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1352.S0 [(0, 24, 32)] && w1352.S0.regions == [2400, 1224, 24]) = true := by
  decide +kernel

theorem w1359_ok : (keeps w1359.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w1359.S0.reg .rsp == some (.ptr 0 32) && w1359.S0.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w1359.S0.reg .r13 == some (.ptr 0 192) && w1359.S0.mem == [] && w1359.S0.regions == [2400] &&
    keeps w1359.S1 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w1359.S1.reg .rdx == some (.bin .add .W64 (.load 0 88 8) (.bin .shl .W64 (.load 0 64 8) (.lit 4))) &&
    w1359.S1.reg .rsi == some (.load 0 88 8) && w1359.S1.reg .rdi == some (.ptr 0 1600) &&
    w1359.S1.reg .rsp == some (.ptr 0 24) && w1359.S1.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w1359.S1.reg .r13 == some (.ptr 0 192) && w1359.S1.reg .r15 == some (.load 0 88 8) &&
    loadSym w1359.S1.mem 0 24 8 == .retAddr && writesWithin w1359.S1 [(0, 24, 32)] &&
    w1359.S1.regions == [2400]) = true := by
  decide +kernel

theorem w1369_ok : (keeps w1369.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r15] &&
    w1369.S0.reg .rax == some (.load 0 1608 8) && w1369.S0.reg .rbx == some (.lit 0) &&
    w1369.S0.reg .rsp == some (.ptr 0 32) && w1369.S0.reg .r12 == some (.load 0 1616 8) &&
    w1369.S0.reg .r13 == some (.load 0 1600 8) && w1369.S0.reg .r14 == some (.load 0 128 8) &&
    loadSym w1369.S0.mem 0 48 8 == .load 0 1608 8 && writesWithin w1369.S0 [(0, 48, 56)] &&
    w1369.S0.regions == [2400] && keeps w1369.S1 [.rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r15] &&
    w1369.S1.reg .rax == some (.load 0 1608 8) && w1369.S1.reg .rdi == some (.reg .rbx) &&
    w1369.S1.reg .rsp == some (.ptr 0 24) && w1369.S1.reg .r12 == some (.load 0 1616 8) &&
    w1369.S1.reg .r13 == some (.load 0 1600 8) && w1369.S1.reg .r14 == some (.load 0 128 8) &&
    loadSym w1369.S1.mem 0 24 8 == .retAddr && loadSym w1369.S1.mem 0 48 8 == .load 0 1608 8 &&
    writesWithin w1369.S1 [(0, 24, 32), (0, 48, 56)] && w1369.S1.regions == [2400] &&
    keeps w1369.S2 [.rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w1369.S2.reg .rax == some (.load 0 1608 8) && w1369.S2.reg .rdi == some (.load 0 120 8) &&
    w1369.S2.reg .rsp == some (.ptr 0 24) && w1369.S2.reg .r12 == some (.load 0 1616 8) &&
    w1369.S2.reg .r13 == some (.load 0 1600 8) && loadSym w1369.S2.mem 0 24 8 == .retAddr &&
    loadSym w1369.S2.mem 0 48 8 == .load 0 1608 8 && writesWithin w1369.S2 [(0, 24, 32), (0, 48, 56)] &&
    w1369.S2.regions == [2400]) = true := by
  decide +kernel

theorem w1377_ok : (keeps w1377.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1377.S0.reg .rbx == some (.lit 0) && w1377.S0.reg .rsp == some (.ptr 0 32) &&
    w1377.S0.reg .r14 == some (.load 0 128 8) && w1377.S0.mem == [] && w1377.S0.regions == [2400] &&
    keeps w1377.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1377.S1.reg .rdi == some (.reg .rbx) && w1377.S1.reg .rsp == some (.ptr 0 24) &&
    w1377.S1.reg .r14 == some (.load 0 128 8) && loadSym w1377.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1377.S1 [(0, 24, 32)] && w1377.S1.regions == [2400]) = true := by
  decide +kernel

theorem w1383_ok : (
    keeps w1383.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1383.S0.reg .rbx == some (.lit 0) && w1383.S0.reg .rsp == some (.ptr 0 32) && w1383.S0.mem == [] &&
    w1383.S0.regions == [2400]) = true := by
  decide +kernel

theorem w1385_ok : (csOk w1385.S0 && keeps w1385.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w1385.S0.reg .rdi == some (.bin .add .W64 (.lit 160) (.bin .add .W64 (.ptr 0 32) (.reg .rbx))) &&
    w1385.S0.reg .rsp == some (.ptr 0 24) && loadSym w1385.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1385.S0 [(0, 24, 32)] && w1385.S0.regions == [2400]) = true := by
  decide +kernel

theorem w1389_ok : (
    keeps w1389.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1389.S0.reg .rbx == some (.bin .add .W64 (.lit 48) (.reg .rbx)) && w1389.S0.reg .rsp == some (.ptr 0 32) &&
    w1389.S0.mem == [] && w1389.S0.regions == [2400] &&
    keeps w1389.S1 [.rax, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1389.S1.reg .rbx == some (.bin .add .W64 (.lit 48) (.reg .rbx)) && w1389.S1.reg .rsi == some (.ptr 0 704) &&
    w1389.S1.reg .rsp == some (.ptr 0 32) && w1389.S1.reg .r14 == some (.lit 0) &&
    loadSym w1389.S1.mem 0 64 8 == .reg .r12 && loadSym w1389.S1.mem 0 96 8 == .reg .r13 &&
    writesWithin w1389.S1 [(0, 64, 72), (0, 96, 104)] && w1389.S1.regions == [2400] &&
    keeps w1389.S2 [.rax, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1389.S2.reg .rbx == some (.bin .add .W64 (.lit 48) (.reg .rbx)) && w1389.S2.reg .rsi == some (.ptr 0 704) &&
    w1389.S2.reg .rsp == some (.ptr 0 32) && w1389.S2.mem == [] && w1389.S2.regions == [2400] &&
    keeps w1389.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1389.S3.reg .rbx == some (.bin .add .W64 (.lit 48) (.reg .rbx)) && w1389.S3.reg .rdi == some (.reg .r15) &&
    w1389.S3.reg .rsp == some (.ptr 0 24) && loadSym w1389.S3.mem 0 24 8 == .retAddr &&
    writesWithin w1389.S3 [(0, 24, 32)] && w1389.S3.regions == [2400]) = true := by
  decide +kernel

theorem w1396_ok : (keeps w1396.S0 [.rax, .rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1396.S0.reg .rsi == some (.ptr 0 704) && w1396.S0.reg .rsp == some (.ptr 0 32) &&
    w1396.S0.reg .r14 == some (.lit 0) && loadSym w1396.S0.mem 0 64 8 == .reg .r12 &&
    loadSym w1396.S0.mem 0 96 8 == .reg .r13 && writesWithin w1396.S0 [(0, 64, 72), (0, 96, 104)] &&
    w1396.S0.regions == [2400] && csOk w1396.S1 && keeps w1396.S1 [.rax, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11] &&
    w1396.S1.reg .rsi == some (.ptr 0 704) && w1396.S1.reg .rsp == some (.ptr 0 32) && w1396.S1.mem == [] &&
    w1396.S1.regions == [2400]) = true := by
  decide +kernel

theorem w1410_ok : (keeps w1410.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w1410.S0.reg .rax == some (.bin .add .W64 (.lit 1728) (.bin .add .W64 (.ptr 0 32) (.bin .mul .W64 (.bin .add .W64
      (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 2))) (.lit 8)))) && w1410.S0.reg .rsp == some (.ptr 0 32) &&
    w1410.S0.reg .r12 == some (.load 1 1744 8) && w1410.S0.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    w1410.S0.reg .r15 == some (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 2))) &&
    w1410.S0.mem == [] && w1410.S0.regions == [2400, 1752, 16] &&
    keeps w1410.S1 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] && w1410.S1.reg .rax == some (.lit 0) &&
    w1410.S1.reg .rcx == some (.ptr 0 1440) && w1410.S1.reg .rdx == some (.lit 0) &&
    w1410.S1.reg .rsp == some (.ptr 0 32) && w1410.S1.reg .r12 == some (.lit 8) &&
    w1410.S1.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    w1410.S1.reg .r15 == some (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 2))) &&
    loadSym w1410.S1.mem 0 1456 8 == .lit 0 && loadSym w1410.S1.mem 0 1448 8 == .lit 8 &&
    loadSym w1410.S1.mem 0 1440 8 == .lit 0 && writesWithin w1410.S1 [(0, 1440, 1464)] &&
    w1410.S1.regions == [2400, 1752, 16] &&
    keeps w1410.S2 [.rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1410.S2.reg .rax == some (.bin .add .W64 (.lit 1728) (.bin .add .W64 (.ptr 0 32) (.bin .mul .W64 (.bin .add .W64
      (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 2))) (.lit 8)))) && w1410.S2.reg .rdi == some (.load 2 8 8) &&
    w1410.S2.reg .rsp == some (.ptr 0 24) && w1410.S2.reg .r12 == some (.load 1 1744 8) &&
    w1410.S2.reg .r15 == some (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 2))) &&
    loadSym w1410.S2.mem 0 24 8 == .retAddr && writesWithin w1410.S2 [(0, 24, 32)] &&
    w1410.S2.regions == [2400, 1752, 16] &&
    keeps w1410.S3 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1410.S3.reg .rbx == some (.load 1 1736 8) && w1410.S3.reg .rsp == some (.ptr 0 32) &&
    w1410.S3.reg .r12 == some (.load 1 1744 8) &&
    w1410.S3.reg .r15 == some (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 2))) &&
    w1410.S3.mem == [] && w1410.S3.regions == [2400, 1752, 16]) = true := by
  decide +kernel

theorem w1416_ok : (csOk w1416.S0 && keeps w1416.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w1416.S0.reg .rdi == some (.reg .rbx) && w1416.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w1416.S0.mem 0 24 8 == .retAddr && writesWithin w1416.S0 [(0, 24, 32)] &&
    w1416.S0.regions == [2400]) = true := by
  decide +kernel

end

end X86.Pilot.LeafBalanceW9
