module

public import X86.Spec.Kit
public import X86.Code.F.Leaf_prove_balance
public meta import X86.Code.F.Leaf_prove_balance
public meta import X86.Sym

/-!
# `prove_balance`: walks `w1570`, `w1596`, `w1601`, `w1604`, `w1622`, `w1639`, `w1655`, `w1663`, `w1668`, `w1675`,
`w1680`, `w1695`

Walk `wI` starts at directive `I` of `Leaf_prove_balance`; the cuts are the loop heads, the frame's restores
and a join (`scripts/walkgen.py`). Region 0 is the frame (aligned to 32 bytes, its base 32 below RSP), or the
pushes and the return address in the entry and exit walks; further regions are the aliases each walk needs.
Each `wI_ok` decides the walk's leaves: registers, writes, regions.
-/

namespace X86.Pilot.LeafBalanceW11

open X86.Sym X86.Code.F.Leaf_prove_balance

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w1570` from directive 1570, `.LLeaf_prove_balance_196:`. -/
def S1570 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1596` from directive 1596, `movq 8(%r12), %rdx`. -/
def S1596 : SState := (init [2400] [(.r12, .ptr 0 1248), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1601` from directive 1601, `movq 48(%rsp), %rdi`. -/
def S1601 : SState := (init [2400] [(.r12, .ptr 0 1248), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1604` from directive 1604, `movq %rbx, %r12`. -/
def S1604 : SState := (init [2400] [(.r12, .ptr 0 1248), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1622` from directive 1622, `movq %rbx, %rcx`. -/
def S1622 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1639` from directive 1639, `movq %rbx, 176(%rsp)`. -/
def S1639 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1655` from directive 1655, `addq $16, %rsp`; regions 1 at `.load 0 736 8`. -/
def S1655 : SState := ((init [2400, 16] [(.r15, .ptr 0 704), (.rsp, .ptr 0 16)]).withAlign 0 5).withAlias (.load 0 736
    8) 1 0
/-- Walk `w1663` from directive 1663, `.LLeaf_prove_balance_221:`; regions 1 at `.reg .rbx`. -/
def S1663 : SState := ((init [2400, 16] [(.r15, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rbx)
    1 0
/-- Walk `w1668` from directive 1668, `.LLeaf_prove_balance_223:`; regions 1 at `.reg .rbx`. -/
def S1668 : SState := ((init [2400, 16] [(.r15, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rbx)
    1 0
/-- Walk `w1675` from directive 1675, `testq %r14, %r14`; regions 1 at `.load 0 656 8`. -/
def S1675 : SState := ((init [2400, 48] [(.r15, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.load 0 656
    8) 1 0
/-- Walk `w1680` from directive 1680, `.LLeaf_prove_balance_226:`; regions 1 at `.load 0 656 8`. -/
def S1680 : SState := ((init [2400, 48] [(.r15, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.load 0 656
    8) 1 0
/-- Walk `w1695` from directive 1695, `leaq -40(%rbp), %rsp`. -/
def S1695 : SState := init [56] [(.rbp, .ptr 0 40)]

sym_walk w1570 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1570 S1570
sym_walk w1596 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1596 S1596
sym_walk w1601 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1601 S1601
sym_walk w1604 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1604 S1604
sym_walk w1622 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1622 S1622
sym_walk w1639 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1639 S1639
sym_walk w1655 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1655 S1655
sym_walk w1663 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1663 S1663
sym_walk w1668 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1668 S1668
sym_walk w1675 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1675 S1675
sym_walk w1680 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1680 S1680
sym_walk w1695 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1695 S1695

theorem w1570_ok : (csOk w1570.S0 && keeps w1570.S0 [.rax, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1570.S0.reg .rcx == some (.load 0 56 8) && w1570.S0.reg .rdx == some (.reg .rbx) &&
    w1570.S0.reg .rsp == some (.ptr 0 32) && w1570.S0.mem == [] && w1570.S0.regions == [2400]) = true := by
  decide +kernel

theorem w1596_ok : (keeps w1596.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w1596.S0.reg .rcx == some (.load 0 1264 8) && w1596.S0.reg .rdx == some (.load 0 1256 8) &&
    w1596.S0.reg .rsi == some (.reg .rbx) && w1596.S0.reg .rdi == some (.reg .r15) &&
    w1596.S0.reg .rsp == some (.ptr 0 24) && w1596.S0.reg .r12 == some (.ptr 0 1248) &&
    loadSym w1596.S0.mem 0 24 8 == .retAddr && writesWithin w1596.S0 [(0, 24, 32)] &&
    w1596.S0.regions == [2400]) = true := by
  decide +kernel

theorem w1601_ok : (keeps w1601.S0 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w1601.S0.reg .rsi == some (.reg .rax) && w1601.S0.reg .rdi == some (.load 0 80 8) &&
    w1601.S0.reg .rsp == some (.ptr 0 24) && w1601.S0.reg .r12 == some (.ptr 0 1248) &&
    loadSym w1601.S0.mem 0 24 8 == .retAddr && writesWithin w1601.S0 [(0, 24, 32)] &&
    w1601.S0.regions == [2400]) = true := by
  decide +kernel

theorem w1604_ok : (keeps w1604.S0 [.rbx, .rbp, .r10, .r11, .r13, .r14] &&
    w1604.S0.reg .rax == some (.load 0 1264 8) && w1604.S0.reg .rcx == some (.ptr 0 432) &&
    w1604.S0.reg .rdx == some (.ptr 0 192) && w1604.S0.reg .rsi == some (.load 0 80 8) &&
    w1604.S0.reg .rdi == some (.ptr 0 704) && w1604.S0.reg .rsp == some (.ptr 0 8) &&
    w1604.S0.reg .r8 == some (.lit 1) && w1604.S0.reg .r9 == some (.lit 1) &&
    w1604.S0.reg .r12 == some (.bin .shl .W64 (.reg .rbx) (.lit 4)) && w1604.S0.reg .r15 == some (.ptr 0 704) &&
    loadSym w1604.S0.mem 0 8 8 == .retAddr && loadSym w1604.S0.mem 0 16 8 == .lit 0 &&
    loadSym w1604.S0.mem 0 440 8 == .load 0 1256 8 && loadSym w1604.S0.mem 0 432 8 == .load 0 1248 8 &&
    loadSym w1604.S0.mem 0 448 8 == .load 0 1264 8 && loadSym w1604.S0.mem 0 208 8 == .lit 0 &&
    loadSym w1604.S0.mem 0 200 8 == .lit 8 && loadSym w1604.S0.mem 0 192 8 == .lit 0 &&
    writesWithin w1604.S0 [(0, 8, 24), (0, 192, 216), (0, 432, 456)] && w1604.S0.regions == [2400] &&
    keeps w1604.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] && w1604.S1.reg .rax == some (.lit 8) &&
    w1604.S1.reg .rcx == some (.lit 0) && w1604.S1.reg .rdx == some (.bin .shl .W64 (.reg .rbx) (.lit 4)) &&
    w1604.S1.reg .rsi == some (.reg .r15) && w1604.S1.reg .rdi == some (.lit 8) &&
    w1604.S1.reg .rsp == some (.ptr 0 24) && w1604.S1.reg .r12 == some (.bin .shl .W64 (.reg .rbx) (.lit 4)) &&
    loadSym w1604.S1.mem 0 24 8 == .retAddr && loadSym w1604.S1.mem 0 208 8 == .lit 0 &&
    loadSym w1604.S1.mem 0 200 8 == .lit 8 && loadSym w1604.S1.mem 0 192 8 == .lit 0 &&
    writesWithin w1604.S1 [(0, 24, 32), (0, 192, 216)] && w1604.S1.regions == [2400] &&
    keeps w1604.S2 [.rbx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w1604.S2.reg .rax == some (.bin .merge .W8 (.lit 1152921504606846975) (.ite (.and (.not (.cmp .ult .W64 (.reg .rbx)
      (.lit 1152921504606846975))) (.not (.cmp .eq .W64 (.reg .rbx) (.lit 1152921504606846975)))) (.lit 1) (.lit 0)))
      && w1604.S2.reg .rsi == some (.lit 8) && w1604.S2.reg .rdi == some (.bin .shl .W64 (.reg .rbx) (.lit 4)) &&
    w1604.S2.reg .rsp == some (.ptr 0 24) && w1604.S2.reg .r12 == some (.bin .shl .W64 (.reg .rbx) (.lit 4)) &&
    loadSym w1604.S2.mem 0 24 8 == .retAddr && writesWithin w1604.S2 [(0, 24, 32)] && w1604.S2.regions == [2400] &&
    keeps w1604.S3 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w1604.S3.reg .rax == some (.bin .merge .W8 (.lit 1152921504606846975) (.ite (.and (.not (.cmp .ult .W64 (.reg .rbx)
      (.lit 1152921504606846975))) (.not (.cmp .eq .W64 (.reg .rbx) (.lit 1152921504606846975)))) (.lit 1) (.lit 0)))
      && w1604.S3.reg .rsp == some (.ptr 0 32) && w1604.S3.reg .r12 == some (.bin .shl .W64 (.reg .rbx) (.lit 4)) &&
    w1604.S3.mem == [] && w1604.S3.regions == [2400]) = true := by
  decide +kernel

theorem w1622_ok : (csOk w1622.S0 && keeps w1622.S0 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1622.S0.reg .rcx == some (.reg .rbx) && w1622.S0.reg .rsp == some (.ptr 0 32) && w1622.S0.mem == [] &&
    w1622.S0.regions == [2400] && keeps w1622.S1 [.rbx, .rbp, .r10, .r11, .r12, .r13, .r14] &&
    w1622.S1.reg .rax == some (.load 0 1264 8) && w1622.S1.reg .rcx == some (.ptr 0 432) &&
    w1622.S1.reg .rdx == some (.ptr 0 192) && w1622.S1.reg .rsi == some (.load 0 80 8) &&
    w1622.S1.reg .rdi == some (.ptr 0 704) && w1622.S1.reg .rsp == some (.ptr 0 8) &&
    w1622.S1.reg .r8 == some (.lit 1) && w1622.S1.reg .r9 == some (.lit 1) &&
    w1622.S1.reg .r15 == some (.ptr 0 704) && loadSym w1622.S1.mem 0 8 8 == .retAddr &&
    loadSym w1622.S1.mem 0 16 8 == .lit 0 && loadSym w1622.S1.mem 0 440 8 == .load 0 1256 8 &&
    loadSym w1622.S1.mem 0 432 8 == .load 0 1248 8 && loadSym w1622.S1.mem 0 448 8 == .load 0 1264 8 &&
    loadSym w1622.S1.mem 0 208 8 == .lit 0 && loadSym w1622.S1.mem 0 200 8 == .reg .rax &&
    loadSym w1622.S1.mem 0 192 8 == .reg .rbx && writesWithin w1622.S1 [(0, 8, 24), (0, 192, 216), (0, 432, 456)] &&
    w1622.S1.regions == [2400] && csOk w1622.S2 && keeps w1622.S2 [.rax, .r8, .r9, .r10, .r11] &&
    w1622.S2.reg .rcx == some (.reg .rbx) && w1622.S2.reg .rdx == some (.reg .r12) &&
    w1622.S2.reg .rsi == some (.reg .r15) && w1622.S2.reg .rdi == some (.reg .rax) &&
    w1622.S2.reg .rsp == some (.ptr 0 24) && loadSym w1622.S2.mem 0 24 8 == .retAddr &&
    loadSym w1622.S2.mem 0 208 8 == .lit 0 && loadSym w1622.S2.mem 0 200 8 == .reg .rax &&
    loadSym w1622.S2.mem 0 192 8 == .reg .rbx && writesWithin w1622.S2 [(0, 24, 32), (0, 192, 216)] &&
    w1622.S2.regions == [2400]) = true := by
  decide +kernel

theorem w1639_ok : (keeps w1639.S0 [.rbx, .rbp, .r10, .r11, .r12, .r13, .r14] &&
    w1639.S0.reg .rax == some (.load 0 1264 8) && w1639.S0.reg .rcx == some (.ptr 0 432) &&
    w1639.S0.reg .rdx == some (.ptr 0 192) && w1639.S0.reg .rsi == some (.load 0 80 8) &&
    w1639.S0.reg .rdi == some (.ptr 0 704) && w1639.S0.reg .rsp == some (.ptr 0 8) &&
    w1639.S0.reg .r8 == some (.lit 1) && w1639.S0.reg .r9 == some (.lit 1) &&
    w1639.S0.reg .r15 == some (.ptr 0 704) && loadSym w1639.S0.mem 0 8 8 == .retAddr &&
    loadSym w1639.S0.mem 0 16 8 == .lit 0 && loadSym w1639.S0.mem 0 440 8 == .load 0 1256 8 &&
    loadSym w1639.S0.mem 0 432 8 == .load 0 1248 8 && loadSym w1639.S0.mem 0 448 8 == .load 0 1264 8 &&
    loadSym w1639.S0.mem 0 208 8 == .reg .rbx && writesWithin w1639.S0 [(0, 8, 24), (0, 208, 216), (0, 432, 456)] &&
    w1639.S0.regions == [2400]) = true := by
  decide +kernel

theorem w1655_ok : (keeps w1655.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w1655.S0.reg .rbx == some (.load 0 736 8) && w1655.S0.reg .rsp == some (.ptr 0 32) &&
    w1655.S0.reg .r12 == some (.load 0 744 8) && w1655.S0.reg .r14 == some (.load 0 728 8) &&
    w1655.S0.reg .r15 == some (.ptr 0 704) && w1655.S0.mem == [] && w1655.S0.regions == [2400, 16] &&
    keeps w1655.S1 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r13] && w1655.S1.reg .rbx == some (.load 0 736 8) &&
    w1655.S1.reg .rdx == some (.load 1 8 8) && w1655.S1.reg .rsi == some (.load 1 0 8) &&
    w1655.S1.reg .rdi == some (.load 0 80 8) && w1655.S1.reg .rsp == some (.ptr 0 24) &&
    w1655.S1.reg .r12 == some (.load 0 744 8) && w1655.S1.reg .r14 == some (.load 0 728 8) &&
    w1655.S1.reg .r15 == some (.ptr 0 704) && loadSym w1655.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1655.S1 [(0, 24, 32)] && w1655.S1.regions == [2400, 16] &&
    keeps w1655.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w1655.S2.reg .rbx == some (.load 0 736 8) && w1655.S2.reg .rdi == some (.load 0 760 8) &&
    w1655.S2.reg .rsp == some (.ptr 0 24) && w1655.S2.reg .r12 == some (.load 0 744 8) &&
    w1655.S2.reg .r14 == some (.load 0 728 8) && w1655.S2.reg .r15 == some (.ptr 0 704) &&
    loadSym w1655.S2.mem 0 24 8 == .retAddr && writesWithin w1655.S2 [(0, 24, 32)] &&
    w1655.S2.regions == [2400, 16] && keeps w1655.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w1655.S3.reg .rbx == some (.load 0 736 8) && w1655.S3.reg .rdi == some (.load 0 712 8) &&
    w1655.S3.reg .rsp == some (.ptr 0 24) && w1655.S3.reg .r12 == some (.load 0 744 8) &&
    w1655.S3.reg .r14 == some (.load 0 728 8) && w1655.S3.reg .r15 == some (.ptr 0 704) &&
    loadSym w1655.S3.mem 0 24 8 == .retAddr && writesWithin w1655.S3 [(0, 24, 32)] &&
    w1655.S3.regions == [2400, 16]) = true := by
  decide +kernel

theorem w1663_ok : (
    keeps w1663.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1663.S0.reg .rsp == some (.ptr 0 32) && w1663.S0.reg .r15 == some (.ptr 0 704) && w1663.S0.mem == [] &&
    w1663.S0.regions == [2400, 16] &&
    keeps w1663.S1 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1663.S1.reg .rdx == some (.load 1 8 8) && w1663.S1.reg .rsi == some (.load 1 0 8) &&
    w1663.S1.reg .rdi == some (.load 0 80 8) && w1663.S1.reg .rsp == some (.ptr 0 24) &&
    w1663.S1.reg .r15 == some (.ptr 0 704) && loadSym w1663.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1663.S1 [(0, 24, 32)] && w1663.S1.regions == [2400, 16] &&
    keeps w1663.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1663.S2.reg .rdi == some (.load 0 760 8) && w1663.S2.reg .rsp == some (.ptr 0 24) &&
    w1663.S2.reg .r15 == some (.ptr 0 704) && loadSym w1663.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1663.S2 [(0, 24, 32)] && w1663.S2.regions == [2400, 16]) = true := by
  decide +kernel

theorem w1668_ok : (
    keeps w1668.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1668.S0.reg .rsp == some (.ptr 0 32) && w1668.S0.reg .r15 == some (.ptr 0 704) && w1668.S0.mem == [] &&
    w1668.S0.regions == [2400, 16] &&
    keeps w1668.S1 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1668.S1.reg .rdx == some (.load 1 8 8) && w1668.S1.reg .rsi == some (.load 1 0 8) &&
    w1668.S1.reg .rdi == some (.load 0 80 8) && w1668.S1.reg .rsp == some (.ptr 0 24) &&
    w1668.S1.reg .r15 == some (.ptr 0 704) && loadSym w1668.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1668.S1 [(0, 24, 32)] && w1668.S1.regions == [2400, 16]) = true := by
  decide +kernel

theorem w1675_ok : (keeps w1675.S0 [.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w1675.S0.reg .rax == some (.load 0 48 8) && w1675.S0.reg .rdx == some (.lit 264) &&
    w1675.S0.reg .rsi == some (.ptr 0 2112) &&
    w1675.S0.reg .rdi == some (.bin .add .W64 (.lit 48) (.load 0 656 8)) && w1675.S0.reg .rsp == some (.ptr 0 24) &&
    w1675.S0.reg .r14 == some (.load 0 64 8) && w1675.S0.reg .r15 == some (.ptr 0 704) &&
    loadSym w1675.S0.mem 0 24 8 == .retAddr && loadSym w1675.S0.mem 1 40 8 == .load 0 64 8 &&
    loadSym w1675.S0.mem 1 32 8 == .load 0 48 8 && loadSym w1675.S0.mem 1 24 8 == .load 0 96 8 &&
    loadSym w1675.S0.mem 1 8 8 == .load 0 1448 8 && loadSym w1675.S0.mem 1 0 8 == .load 0 1440 8 &&
    loadSym w1675.S0.mem 1 16 8 == .load 0 1456 8 && writesWithin w1675.S0 [(0, 24, 32), (1, 0, 48)] &&
    w1675.S0.regions == [2400, 48] &&
    keeps w1675.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w1675.S1.reg .rdi == some (.reg .rbx) && w1675.S1.reg .rsp == some (.ptr 0 24) &&
    w1675.S1.reg .r14 == some (.load 0 64 8) && w1675.S1.reg .r15 == some (.ptr 0 704) &&
    loadSym w1675.S1.mem 0 24 8 == .retAddr && writesWithin w1675.S1 [(0, 24, 32)] &&
    w1675.S1.regions == [2400, 48]) = true := by
  decide +kernel

theorem w1680_ok : (keeps w1680.S0 [.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1680.S0.reg .rax == some (.load 0 48 8) && w1680.S0.reg .rdx == some (.lit 264) &&
    w1680.S0.reg .rsi == some (.ptr 0 2112) &&
    w1680.S0.reg .rdi == some (.bin .add .W64 (.lit 48) (.load 0 656 8)) && w1680.S0.reg .rsp == some (.ptr 0 24) &&
    w1680.S0.reg .r15 == some (.ptr 0 704) && loadSym w1680.S0.mem 0 24 8 == .retAddr &&
    loadSym w1680.S0.mem 1 40 8 == .reg .r14 && loadSym w1680.S0.mem 1 32 8 == .load 0 48 8 &&
    loadSym w1680.S0.mem 1 24 8 == .load 0 96 8 && loadSym w1680.S0.mem 1 8 8 == .load 0 1448 8 &&
    loadSym w1680.S0.mem 1 0 8 == .load 0 1440 8 && loadSym w1680.S0.mem 1 16 8 == .load 0 1456 8 &&
    writesWithin w1680.S0 [(0, 24, 32), (1, 0, 48)] && w1680.S0.regions == [2400, 48]) = true := by
  decide +kernel

theorem w1695_ok : (keeps w1695.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1695.S0.reg .rbx == some (.load 0 0 8) && w1695.S0.reg .rbp == some (.load 0 40 8) &&
    w1695.S0.reg .rsp == some (.ptr 0 56) && w1695.S0.reg .r12 == some (.load 0 8 8) &&
    w1695.S0.reg .r13 == some (.load 0 16 8) && w1695.S0.reg .r14 == some (.load 0 24 8) &&
    w1695.S0.reg .r15 == some (.load 0 32 8) && w1695.S0.mem == [] && w1695.S0.regions == [56]) = true := by
  decide +kernel

end

end X86.Pilot.LeafBalanceW11
