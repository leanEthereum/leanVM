module

public import X86.Spec.Kit
public import X86.Code.F.Leaf_prove_balance
public meta import X86.Code.F.Leaf_prove_balance
public meta import X86.Sym

/-!
# `prove_balance`: walks `w1245`, `w1255`, `w1279`, `w1284`, `w1290`, `w1293`, `w1298`, `w1306`, `w1309`, `w1319`,
`w1326`, `w1330`

Walk `wI` starts at directive `I` of `Leaf_prove_balance`; the cuts are the loop heads, the frame's restores
and a join (`scripts/walkgen.py`). Region 0 is the frame (aligned to 32 bytes, its base 32 below RSP), or the
pushes and the return address in the entry and exit walks; further regions are the aliases each walk needs.
Each `wI_ok` decides the walk's leaves: registers, writes, regions.
-/

namespace X86.Pilot.LeafBalanceW8

open X86.Sym X86.Code.F.Leaf_prove_balance

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w1245` from directive 1245, `movq %rax, %rbx`; regions 1 at `.bin .add .W64 (.load 0 88 8) (.bin .shl
.W64 (.load 0 48 8) (.lit 4))`, 2 at `.bin .add .W64 (.load 0 416 8) (.bin .shl .W64 (.bin .add .W64 (.load 0
48 8) (.lit 1)) (.lit 4))` -16. -/
def S1245 : SState := (((init [2400, 16, 24] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.load 0 88
    8) (.bin .shl .W64 (.load 0 48 8) (.lit 4))) 1 0).withAlias (.bin .add .W64 (.load 0 416 8) (.bin .shl .W64 (.bin
    .add .W64 (.load 0 48 8) (.lit 1)) (.lit 4))) 2 16
/-- Walk `w1255` from directive 1255, `movq 16(%rsp), %rcx`; regions 1 at `.bin .add .W64 (.load 0 416 8) (.bin
.shl .W64 (.load 0 48 8) (.lit 4))`, 2 at `.bin .add .W64 (.load 0 416 8) (.bin .shl .W64 (.reg .r13) (.lit
4))` -16. -/
def S1255 : SState := (((init [2400, 16, 24] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.load 0
    416 8) (.bin .shl .W64 (.load 0 48 8) (.lit 4))) 1 0).withAlias (.bin .add .W64 (.load 0 416 8) (.bin .shl .W64
    (.reg .r13) (.lit 4))) 2 16
/-- Walk `w1279` from directive 1279, `movq %r13, %rcx`. -/
def S1279 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1284` from directive 1284, `movq 376(%rsp), %rax`. -/
def S1284 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1290` from directive 1290, `xorl %ebx, %ebx`. -/
def S1290 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1293` from directive 1293, `.LLeaf_prove_balance_149:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.reg
.rbx)`. -/
def S1293 : SState := ((init [2400, 560] [(.r13, .ptr 0 192), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add
    .W64 (.ptr 0 32) (.reg .rbx)) 1 0
/-- Walk `w1298` from directive 1298, `.LLeaf_prove_balance_151:`. -/
def S1298 : SState := (init [2400] [(.r13, .ptr 0 192), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1306` from directive 1306, `movl $1, %eax`. -/
def S1306 : SState := (init [2400] [(.r13, .ptr 0 192), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1309` from directive 1309, `.LLeaf_prove_balance_153:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.reg
.r14)`. -/
def S1309 : SState := ((init [2400, 168] [(.r13, .ptr 0 192), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add
    .W64 (.ptr 0 32) (.reg .r14)) 1 0
/-- Walk `w1319` from directive 1319, `addq $48, %r14`. -/
def S1319 : SState := (init [2400] [(.r13, .ptr 0 192), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1326` from directive 1326, `leaq 1568(%rsp), %rdi`. -/
def S1326 : SState := (init [2400] [(.r13, .ptr 0 192), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w1330` from directive 1330, `movq 1576(%rsp), %rsi`. -/
def S1330 : SState := (init [2400] [(.r13, .ptr 0 192), (.rsp, .ptr 0 32)]).withAlign 0 5

sym_walk w1245 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1245 S1245
sym_walk w1255 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1255 S1255
sym_walk w1279 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1279 S1279
sym_walk w1284 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1284 S1284
sym_walk w1290 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1290 S1290
sym_walk w1293 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1293 S1293
sym_walk w1298 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1298 S1298
sym_walk w1306 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1306 S1306
sym_walk w1309 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1309 S1309
sym_walk w1319 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1319 S1319
sym_walk w1326 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1326 S1326
sym_walk w1330 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 1330 S1330

theorem w1245_ok : (keeps w1245.S0 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11] &&
    w1245.S0.reg .rax == some (.bin .add .W64 (.load 0 416 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 48 8) (.lit 1))
      (.lit 4))) && w1245.S0.reg .rbx == some (.reg .rax) && w1245.S0.reg .rdi == some (.ptr 0 1848) &&
    w1245.S0.reg .rsp == some (.ptr 0 24) && w1245.S0.reg .r12 == some (.load 0 64 8) &&
    w1245.S0.reg .r13 == some (.bin .add .W64 (.load 0 48 8) (.lit 1)) &&
    w1245.S0.reg .r14 == some (.load 0 128 8) && w1245.S0.reg .r15 == some (.load 0 416 8) &&
    loadSym w1245.S0.mem 0 24 8 == .retAddr &&
    loadSym w1245.S0.mem 0 424 8 == .bin .add .W64 (.load 0 48 8) (.lit 1) &&
    loadSym w1245.S0.mem 1 8 8 == .reg .rdx && loadSym w1245.S0.mem 1 0 8 == .reg .rax &&
    writesWithin w1245.S0 [(0, 24, 32), (0, 40, 48), (0, 424, 432), (1, 0, 16)] &&
    w1245.S0.regions == [2400, 16, 24] && keeps w1245.S1 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11] &&
    w1245.S1.reg .rax == some (.load 2 8 8) && w1245.S1.reg .rbx == some (.reg .rax) &&
    w1245.S1.reg .rcx == some (.load 2 0 8) && w1245.S1.reg .rdi == some (.ptr 0 1848) &&
    w1245.S1.reg .rsp == some (.ptr 0 24) && w1245.S1.reg .r12 == some (.load 0 64 8) &&
    w1245.S1.reg .r13 == some (.bin .add .W64 (.load 0 48 8) (.lit 1)) &&
    w1245.S1.reg .r14 == some (.load 0 128 8) && w1245.S1.reg .r15 == some (.load 0 416 8) &&
    loadSym w1245.S1.mem 0 24 8 == .retAddr && loadSym w1245.S1.mem 0 96 8 == .load 2 8 8 &&
    loadSym w1245.S1.mem 0 136 8 == .load 2 0 8 &&
    loadSym w1245.S1.mem 0 424 8 == .bin .add .W64 (.load 0 48 8) (.lit 1) &&
    loadSym w1245.S1.mem 1 8 8 == .reg .rdx && loadSym w1245.S1.mem 1 0 8 == .reg .rax &&
    writesWithin w1245.S1 [(0, 24, 32), (0, 40, 48), (0, 96, 104), (0, 136, 144), (0, 424, 432), (1, 0, 16)] &&
    w1245.S1.regions == [2400, 16, 24] && keeps w1245.S2 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w1245.S2.reg .rax == some (.load 0 88 8) && w1245.S2.reg .rbx == some (.reg .rax) &&
    w1245.S2.reg .rcx == some (.load 0 48 8) && w1245.S2.reg .rdi == some (.ptr 0 408) &&
    w1245.S2.reg .rsp == some (.ptr 0 24) && w1245.S2.reg .r13 == some (.bin .add .W64 (.load 0 48 8) (.lit 1)) &&
    w1245.S2.reg .r14 == some (.load 0 128 8) && w1245.S2.reg .r15 == some (.reg .rdx) &&
    loadSym w1245.S2.mem 0 24 8 == .retAddr && writesWithin w1245.S2 [(0, 24, 32)] &&
    w1245.S2.regions == [2400, 16, 24]) = true := by
  decide +kernel

theorem w1255_ok : (keeps w1255.S0 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1255.S0.reg .rax == some (.bin .add .W64 (.load 0 416 8) (.bin .shl .W64 (.reg .r13) (.lit 4))) &&
    w1255.S0.reg .rdi == some (.ptr 0 1848) && w1255.S0.reg .rsp == some (.ptr 0 24) &&
    w1255.S0.reg .r12 == some (.load 0 64 8) && w1255.S0.reg .r15 == some (.load 0 416 8) &&
    loadSym w1255.S0.mem 0 24 8 == .retAddr && loadSym w1255.S0.mem 0 424 8 == .reg .r13 &&
    loadSym w1255.S0.mem 1 8 8 == .reg .r15 && loadSym w1255.S0.mem 1 0 8 == .reg .rbx &&
    writesWithin w1255.S0 [(0, 24, 32), (0, 40, 48), (0, 424, 432), (1, 0, 16)] &&
    w1255.S0.regions == [2400, 16, 24] &&
    keeps w1255.S1 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1255.S1.reg .rax == some (.load 2 8 8) && w1255.S1.reg .rcx == some (.load 2 0 8) &&
    w1255.S1.reg .rdi == some (.ptr 0 1848) && w1255.S1.reg .rsp == some (.ptr 0 24) &&
    w1255.S1.reg .r12 == some (.load 0 64 8) && w1255.S1.reg .r15 == some (.load 0 416 8) &&
    loadSym w1255.S1.mem 0 24 8 == .retAddr && loadSym w1255.S1.mem 0 96 8 == .load 2 8 8 &&
    loadSym w1255.S1.mem 0 136 8 == .load 2 0 8 && loadSym w1255.S1.mem 0 424 8 == .reg .r13 &&
    loadSym w1255.S1.mem 1 8 8 == .reg .r15 && loadSym w1255.S1.mem 1 0 8 == .reg .rbx &&
    writesWithin w1255.S1 [(0, 24, 32), (0, 40, 48), (0, 96, 104), (0, 136, 144), (0, 424, 432), (1, 0, 16)] &&
    w1255.S1.regions == [2400, 16, 24]) = true := by
  decide +kernel

theorem w1279_ok : (csOk w1279.S0 && keeps w1279.S0 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1279.S0.reg .rcx == some (.reg .r13) && w1279.S0.reg .rsp == some (.ptr 0 32) && w1279.S0.mem == [] &&
    w1279.S0.regions == [2400]) = true := by
  decide +kernel

theorem w1284_ok : (csOk w1284.S0 && keeps w1284.S0 [.rcx, .r8, .r9, .r10, .r11] &&
    w1284.S0.reg .rax == some (.load 0 408 8) && w1284.S0.reg .rdx == some (.lit 144) &&
    w1284.S0.reg .rsi == some (.ptr 0 432) && w1284.S0.reg .rdi == some (.ptr 0 704) &&
    w1284.S0.reg .rsp == some (.ptr 0 24) && loadSym w1284.S0.mem 0 24 8 == .retAddr &&
    loadSym w1284.S0.mem 0 56 8 == .load 0 408 8 && writesWithin w1284.S0 [(0, 24, 32), (0, 56, 64)] &&
    w1284.S0.regions == [2400]) = true := by
  decide +kernel

theorem w1290_ok : (keeps w1290.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w1290.S0.reg .rbx == some (.lit 0) && w1290.S0.reg .rsp == some (.ptr 0 32) &&
    w1290.S0.reg .r13 == some (.ptr 0 192) && w1290.S0.reg .r15 == some (.load 0 168 8) && w1290.S0.mem == [] &&
    w1290.S0.regions == [2400]) = true := by
  decide +kernel

theorem w1293_ok : (keeps w1293.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1293.S0.reg .rbx == some (.bin .add .W64 (.lit 24) (.reg .rbx)) && w1293.S0.reg .rsp == some (.ptr 0 32) &&
    w1293.S0.reg .r13 == some (.ptr 0 192) && w1293.S0.mem == [] && w1293.S0.regions == [2400, 560] &&
    keeps w1293.S1 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1293.S1.reg .rbx == some (.bin .add .W64 (.lit 24) (.reg .rbx)) && w1293.S1.reg .rdx == some (.lit 144) &&
    w1293.S1.reg .rsi == some (.ptr 0 704) && w1293.S1.reg .rdi == some (.ptr 0 192) &&
    w1293.S1.reg .rsp == some (.ptr 0 24) && w1293.S1.reg .r13 == some (.ptr 0 192) &&
    loadSym w1293.S1.mem 0 24 8 == .retAddr && writesWithin w1293.S1 [(0, 24, 32)] &&
    w1293.S1.regions == [2400, 560] &&
    keeps w1293.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1293.S2.reg .rdi == some (.load 1 552 8) && w1293.S2.reg .rsp == some (.ptr 0 24) &&
    w1293.S2.reg .r13 == some (.ptr 0 192) && loadSym w1293.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1293.S2 [(0, 24, 32)] && w1293.S2.regions == [2400, 560]) = true := by
  decide +kernel

theorem w1298_ok : (keeps w1298.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1298.S0.reg .rbx == some (.bin .add .W64 (.lit 24) (.reg .rbx)) && w1298.S0.reg .rsp == some (.ptr 0 32) &&
    w1298.S0.reg .r13 == some (.ptr 0 192) && w1298.S0.mem == [] && w1298.S0.regions == [2400] &&
    keeps w1298.S1 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1298.S1.reg .rbx == some (.bin .add .W64 (.lit 24) (.reg .rbx)) && w1298.S1.reg .rdx == some (.lit 144) &&
    w1298.S1.reg .rsi == some (.ptr 0 704) && w1298.S1.reg .rdi == some (.ptr 0 192) &&
    w1298.S1.reg .rsp == some (.ptr 0 24) && w1298.S1.reg .r13 == some (.ptr 0 192) &&
    loadSym w1298.S1.mem 0 24 8 == .retAddr && writesWithin w1298.S1 [(0, 24, 32)] &&
    w1298.S1.regions == [2400]) = true := by
  decide +kernel

theorem w1306_ok : (keeps w1306.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1306.S0.reg .rax == some (.lit 1) && w1306.S0.reg .rbx == some (.bin .shl .W64 (.lit 1) (.reg .r15)) &&
    w1306.S0.reg .rsp == some (.ptr 0 32) && w1306.S0.reg .r13 == some (.ptr 0 192) &&
    w1306.S0.reg .r14 == some (.lit 16) && w1306.S0.mem == [] && w1306.S0.regions == [2400]) = true := by
  decide +kernel

theorem w1309_ok : (keeps w1309.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1309.S0.reg .rdx == some (.load 1 160 8) && w1309.S0.reg .rsi == some (.load 1 152 8) &&
    w1309.S0.reg .rdi == some (.load 0 80 8) && w1309.S0.reg .rsp == some (.ptr 0 24) &&
    w1309.S0.reg .r13 == some (.ptr 0 192) && loadSym w1309.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1309.S0 [(0, 24, 32)] && w1309.S0.regions == [2400, 168] &&
    keeps w1309.S1 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1309.S1.reg .rdx == some (.reg .rbx) && w1309.S1.reg .rsi == some (.load 1 152 8) &&
    w1309.S1.reg .rdi == some (.load 0 80 8) && w1309.S1.reg .rsp == some (.ptr 0 24) &&
    w1309.S1.reg .r13 == some (.ptr 0 192) && loadSym w1309.S1.mem 0 24 8 == .retAddr &&
    loadSym w1309.S1.mem 1 160 8 == .reg .rbx && writesWithin w1309.S1 [(0, 24, 32), (1, 160, 168)] &&
    w1309.S1.regions == [2400, 168]) = true := by
  decide +kernel

theorem w1319_ok : (keeps w1319.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1319.S0.reg .rsp == some (.ptr 0 32) && w1319.S0.reg .r13 == some (.ptr 0 192) &&
    w1319.S0.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) && w1319.S0.mem == [] &&
    w1319.S0.regions == [2400] && keeps w1319.S1 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1319.S1.reg .rbx == some (.load 0 80 8) && w1319.S1.reg .rsi == some (.lit 0) &&
    w1319.S1.reg .rdi == some (.load 0 80 8) && w1319.S1.reg .rsp == some (.ptr 0 24) &&
    w1319.S1.reg .r13 == some (.ptr 0 192) && w1319.S1.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) &&
    loadSym w1319.S1.mem 0 24 8 == .retAddr && writesWithin w1319.S1 [(0, 24, 32)] &&
    w1319.S1.regions == [2400]) = true := by
  decide +kernel

theorem w1326_ok : (keeps w1326.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1326.S0.reg .rdx == some (.reg .r15) && w1326.S0.reg .rsi == some (.reg .rbx) &&
    w1326.S0.reg .rdi == some (.ptr 0 1600) && w1326.S0.reg .rsp == some (.ptr 0 24) &&
    w1326.S0.reg .r13 == some (.ptr 0 192) && loadSym w1326.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1326.S0 [(0, 24, 32)] && w1326.S0.regions == [2400]) = true := by
  decide +kernel

theorem w1330_ok : (keeps w1330.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1330.S0.reg .rdx == some (.load 0 1616 8) && w1330.S0.reg .rsi == some (.load 0 1608 8) &&
    w1330.S0.reg .rdi == some (.ptr 0 1440) && w1330.S0.reg .rsp == some (.ptr 0 24) &&
    w1330.S0.reg .r13 == some (.ptr 0 192) && loadSym w1330.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1330.S0 [(0, 24, 32)] && w1330.S0.regions == [2400]) = true := by
  decide +kernel

end

end X86.Pilot.LeafBalanceW8
