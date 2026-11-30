module

public import X86.Spec.Kit
public import X86.Code.F.Leaf_prove_balance
public meta import X86.Code.F.Leaf_prove_balance
public meta import X86.Sym
public import X86.Code.F.New_call_22

/-!
# `prove_balance`: walks `w787`, `w806`, `w835`, `w850`, `w852`, `w860`, `w872`, `w891`, `w898`, `w911`, `w924`,
`w934`

Walk `wI` starts at directive `I` of `Leaf_prove_balance`; the cuts are the loop heads, the frame's restores
and a join (`scripts/walkgen.py`). Region 0 is the frame (aligned to 32 bytes, its base 32 below RSP), or the
pushes and the return address in the entry and exit walks; further regions are the aliases each walk needs.
Each `wI_ok` decides the walk's leaves: registers, writes, regions.
-/

namespace X86.Pilot.LeafBalanceW5

open X86.Sym X86.Code.F.Leaf_prove_balance

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w787` from directive 787, `.LLeaf_prove_balance_103:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin
.mul .W64 (.reg .rcx) (.lit 8))`. -/
def S787 : SState := ((init [2400, 680] [(.rsi, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add
    .W64 (.ptr 0 32) (.bin .mul .W64 (.reg .rcx) (.lit 8))) 1 0
/-- Walk `w806` from directive 806, `.LLeaf_prove_balance_105:`; regions 1 at `.reg .rcx`, 2 at `.load 1 0 8`, 3
at `.bin .add .W64 (.load 2 8 8) (.bin .shl .W64 (.bin .add .W64 (.bin .sub .W64 (.load 2 16 8) (.lit 1))
(.bin .mul .W64 (.bin .sub .W64 (.load 2 16 8) (.lit 1)) (.lit 2))) (.lit 4))`, 4 at `.bin .add .W64 (.ptr 0
32) (.bin .mul .W64 (.reg .rax) (.lit 8))`, 5 at `.bin .add .W64 (.bin .shl .W64 (.bin .add .W64 (.bin .sub
.W64 (.load 2 16 8) (.lit 1)) (.bin .mul .W64 (.bin .sub .W64 (.load 2 16 8) (.lit 1)) (.lit 2))) (.lit 4))
(.load 2 8 8)`. -/
def S806 : SState := ((((((init [2400, 8, 24, 8, 712, 48] [(.rsi, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0
    5).withAlias (.reg .rcx) 1 0).withAlias (.load 1 0 8) 2 0).withAlias (.bin .add .W64 (.load 2 8 8) (.bin .shl .W64
    (.bin .add .W64 (.bin .sub .W64 (.load 2 16 8) (.lit 1)) (.bin .mul .W64 (.bin .sub .W64 (.load 2 16 8) (.lit 1))
    (.lit 2))) (.lit 4))) 3 0).withAlias (.bin .add .W64 (.ptr 0 32) (.bin .mul .W64 (.reg .rax) (.lit 8))) 4
    0).withAlias (.bin .add .W64 (.bin .shl .W64 (.bin .add .W64 (.bin .sub .W64 (.load 2 16 8) (.lit 1)) (.bin .mul
    .W64 (.bin .sub .W64 (.load 2 16 8) (.lit 1)) (.lit 2))) (.lit 4)) (.load 2 8 8)) 5 0
/-- Walk `w835` from directive 835, `leaq 560(%rsp), %rax`. -/
def S835 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w850` from directive 850, `movq %rbx, %rdi`. -/
def S850 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w852` from directive 852, `movq %rax, %rbx`. -/
def S852 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w860` from directive 860, `movq %rax, %r15`. -/
def S860 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w872` from directive 872, `.LLeaf_prove_balance_111:`. -/
def S872 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w891` from directive 891, `subq %r12, %rbx`. -/
def S891 : SState := (init [2400] [(.r13, .ptr 0 1848), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w898` from directive 898, `movq %r12, 1864(%rsp)`. -/
def S898 : SState := (init [2400] [(.r13, .ptr 0 1848), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w911` from directive 911, `.LLeaf_prove_balance_115:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin
.mul .W64 (.reg .r13) (.lit 2))`, 2 at `.bin .add .W64 (.ptr 0 32) (.reg .r13)`. -/
def S911 : SState := (((init [2400, 104, 408] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.ptr 0
    32) (.bin .mul .W64 (.reg .r13) (.lit 2))) 1 0).withAlias (.bin .add .W64 (.ptr 0 32) (.reg .r13)) 2 0
/-- Walk `w924` from directive 924, `testq %rax, %rax`. -/
def S924 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w934` from directive 934, `cmpq $0, 384(%rsp,%r13)`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.reg
.r13)`. -/
def S934 : SState := ((init [2400, 408] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.ptr 0 32)
    (.reg .r13)) 1 0

sym_walk w787 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 787 S787
sym_walk w806 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 806 S806
sym_walk w835 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 835 S835
sym_walk w850 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 850 S850
sym_walk w852 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 852 S852
sym_walk w860 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 860 S860
sym_walk w872 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 872 S872
sym_walk w891 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 891 S891
sym_walk w898 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 898 S898
sym_walk w911 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 911 S911
sym_walk w924 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 924 S924
sym_walk w934 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 934 S934

theorem w787_ok : (csOk w787.S0 && keeps w787.S0 [.rdx, .rdi, .r8, .r9, .r10, .r11] &&
    w787.S0.reg .rax == some (.bin .add .W64 (.lit 24) (.reg .rax)) &&
    w787.S0.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && w787.S0.reg .rsi == some (.ptr 0 704) &&
    w787.S0.reg .rsp == some (.ptr 0 32) && loadSym w787.S0.mem 1 672 8 == .reg .rax &&
    writesWithin w787.S0 [(1, 672, 680)] && w787.S0.regions == [2400, 680] && csOk w787.S1 &&
    keeps w787.S1 [.rdx, .rdi, .r8, .r9, .r11] && w787.S1.reg .rax == some (.lit 1) &&
    w787.S1.reg .rcx == some (.ptr 0 192) && w787.S1.reg .rsi == some (.ptr 0 704) &&
    w787.S1.reg .rsp == some (.ptr 0 32) && loadSym w787.S1.mem 0 200 8 == .load 0 712 8 &&
    loadSym w787.S1.mem 0 192 8 == .load 0 704 8 && loadSym w787.S1.mem 0 208 8 == .load 0 720 8 &&
    loadSym w787.S1.mem 1 672 8 == .reg .rax && writesWithin w787.S1 [(0, 192, 216), (1, 672, 680)] &&
    w787.S1.regions == [2400, 680]) = true := by
  decide +kernel

theorem w806_ok : (csOk w806.S0 && keeps w806.S0 [.rax, .rcx, .r8, .r9, .r10, .r11] &&
    w806.S0.reg .rdx == some (.load 1 0 8) && w806.S0.reg .rsi == some (.ptr 0 704) &&
    w806.S0.reg .rdi == some (.load 2 16 8) && w806.S0.reg .rsp == some (.ptr 0 32) && w806.S0.mem == [] &&
    w806.S0.regions == [2400, 8, 24, 8, 712, 48] && csOk w806.S1 && keeps w806.S1 [.rax, .rcx, .r9, .r10, .r11] &&
    w806.S1.reg .rdx == some (.load 2 8 8) && w806.S1.reg .rsi == some (.ptr 0 704) &&
    w806.S1.reg .rdi == some (.load 3 0 8) && w806.S1.reg .rsp == some (.ptr 0 32) &&
    w806.S1.reg .r8 == some (.bin .shl .W64 (.bin .add .W64 (.bin .sub .W64 (.load 2 16 8) (.lit 1)) (.bin .mul .W64
      (.bin
      .sub .W64 (.load 2 16 8) (.lit 1)) (.lit 2))) (.lit 4)) &&
    loadSym w806.S1.mem 2 16 8 == .bin .sub .W64 (.load 2 16 8) (.lit 1) && writesWithin w806.S1 [(2, 16, 24)] &&
    w806.S1.regions == [2400, 8, 24, 8, 712, 48] && csOk w806.S2 && keeps w806.S2 [.r9, .r10, .r11] &&
    w806.S2.reg .rax == some (.bin .add .W64 (.lit 6) (.reg .rax)) &&
    w806.S2.reg .rcx == some (.bin .add .W64 (.lit 8) (.reg .rcx)) && w806.S2.reg .rdx == some (.load 5 40 8) &&
    w806.S2.reg .rsi == some (.ptr 0 704) && w806.S2.reg .rdi == some (.load 3 0 8) &&
    w806.S2.reg .rsp == some (.ptr 0 32) &&
    w806.S2.reg .r8 == some (.bin .shl .W64 (.bin .add .W64 (.bin .sub .W64 (.load 2 16 8) (.lit 1)) (.bin .mul .W64
      (.bin
      .sub .W64 (.load 2 16 8) (.lit 1)) (.lit 2))) (.lit 4)) && loadSym w806.S2.mem 4 704 8 == .load 5 40 8 &&
    loadSym w806.S2.mem 4 696 8 == .load 5 32 8 && loadSym w806.S2.mem 4 688 8 == .load 5 24 8 &&
    loadSym w806.S2.mem 4 680 8 == .load 5 16 8 && loadSym w806.S2.mem 4 672 8 == .load 5 8 8 &&
    loadSym w806.S2.mem 4 664 8 == .load 3 0 8 &&
    loadSym w806.S2.mem 2 16 8 == .bin .sub .W64 (.load 2 16 8) (.lit 1) &&
    writesWithin w806.S2 [(2, 16, 24), (4, 664, 712)] && w806.S2.regions == [2400, 8, 24, 8, 712, 48] &&
    csOk w806.S3 && keeps w806.S3 [.r9, .r10, .r11] &&
    w806.S3.reg .rax == some (.bin .add .W64 (.lit 6) (.reg .rax)) &&
    w806.S3.reg .rcx == some (.bin .add .W64 (.lit 8) (.reg .rcx)) && w806.S3.reg .rdx == some (.lit 144) &&
    w806.S3.reg .rsi == some (.ptr 0 704) && w806.S3.reg .rdi == some (.ptr 0 432) &&
    w806.S3.reg .rsp == some (.ptr 0 24) &&
    w806.S3.reg .r8 == some (.bin .shl .W64 (.bin .add .W64 (.bin .sub .W64 (.load 2 16 8) (.lit 1)) (.bin .mul .W64
      (.bin
      .sub .W64 (.load 2 16 8) (.lit 1)) (.lit 2))) (.lit 4)) && loadSym w806.S3.mem 0 24 8 == .retAddr &&
    loadSym w806.S3.mem 0 160 8 == .reg .r13 && loadSym w806.S3.mem 0 168 8 == .reg .r10 &&
    loadSym w806.S3.mem 4 704 8 == .load 5 40 8 && loadSym w806.S3.mem 4 696 8 == .load 5 32 8 &&
    loadSym w806.S3.mem 4 688 8 == .load 5 24 8 && loadSym w806.S3.mem 4 680 8 == .load 5 16 8 &&
    loadSym w806.S3.mem 4 672 8 == .load 5 8 8 && loadSym w806.S3.mem 4 664 8 == .load 3 0 8 &&
    loadSym w806.S3.mem 2 16 8 == .bin .sub .W64 (.load 2 16 8) (.lit 1) &&
    writesWithin w806.S3 [(0, 24, 32), (0, 160, 176), (2, 16, 24), (4, 664, 712)] &&
    w806.S3.regions == [2400, 8, 24, 8, 712, 48]) = true := by
  decide +kernel

theorem w835_ok : (keeps w835.S0 [.rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w835.S0.reg .rax == some (.lit 0) && w835.S0.reg .rbx == some (.load 0 80 8) &&
    w835.S0.reg .rsi == some (.lit 0) && w835.S0.reg .rdi == some (.load 0 80 8) &&
    w835.S0.reg .rsp == some (.ptr 0 24) && w835.S0.reg .r15 == some (.lit 8) &&
    loadSym w835.S0.mem 0 24 8 == .retAddr && loadSym w835.S0.mem 0 640 8 == .lit 0 &&
    loadSym w835.S0.mem 0 632 8 == .lit 8 && loadSym w835.S0.mem 0 608 8 == .lit 8 &&
    loadSym w835.S0.mem 0 584 8 == .lit 8 && loadSym w835.S0.mem 0 576 8 == .lit 0 &&
    loadSym w835.S0.mem 0 624 8 == .lit 0 && loadSym w835.S0.mem 0 616 8 == .lit 0 &&
    loadSym w835.S0.mem 0 600 8 == .lit 0 && loadSym w835.S0.mem 0 592 8 == .lit 0 &&
    writesWithin w835.S0 [(0, 24, 32), (0, 576, 648)] && w835.S0.regions == [2400]) = true := by
  decide +kernel

theorem w850_ok : (csOk w850.S0 && keeps w850.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w850.S0.reg .rdi == some (.reg .rbx) && w850.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w850.S0.mem 0 24 8 == .retAddr && writesWithin w850.S0 [(0, 24, 32)] &&
    w850.S0.regions == [2400]) = true := by
  decide +kernel

theorem w852_ok : (keeps w852.S0 [.rax, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w852.S0.reg .rbx == some (.reg .rax) && w852.S0.reg .rcx == some (.lit 0) &&
    w852.S0.reg .rsp == some (.ptr 0 32) && w852.S0.reg .r13 == some (.reg .rdx) &&
    loadSym w852.S0.mem 0 144 8 == .reg .rdx && loadSym w852.S0.mem 0 56 8 == .reg .rax &&
    loadSym w852.S0.mem 0 64 8 == .reg .r12 && loadSym w852.S0.mem 0 40 8 == .lit 0 &&
    loadSym w852.S0.mem 0 424 8 == .lit 0 && loadSym w852.S0.mem 0 416 8 == .reg .r15 &&
    loadSym w852.S0.mem 0 408 8 == .reg .r12 &&
    writesWithin w852.S0 [(0, 40, 48), (0, 56, 72), (0, 144, 152), (0, 408, 432)] && w852.S0.regions == [2400] &&
    keeps w852.S1 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w852.S1.reg .rbx == some (.reg .rax) && w852.S1.reg .rsi == some (.lit 8) &&
    w852.S1.reg .rdi == some (.bin .shl .W64 (.reg .r12) (.lit 4)) && w852.S1.reg .rsp == some (.ptr 0 24) &&
    w852.S1.reg .r13 == some (.reg .rdx) && loadSym w852.S1.mem 0 24 8 == .retAddr &&
    writesWithin w852.S1 [(0, 24, 32)] && w852.S1.regions == [2400]) = true := by
  decide +kernel

theorem w860_ok : (
    keeps w860.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w860.S0.reg .rsp == some (.ptr 0 32) && w860.S0.reg .r15 == some (.reg .rax) && w860.S0.mem == [] &&
    w860.S0.regions == [2400] &&
    keeps w860.S1 [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w860.S1.reg .rcx == some (.lit 0) && w860.S1.reg .rsp == some (.ptr 0 32) &&
    w860.S1.reg .r15 == some (.reg .rax) && loadSym w860.S1.mem 0 144 8 == .reg .r13 &&
    loadSym w860.S1.mem 0 56 8 == .reg .rbx && loadSym w860.S1.mem 0 64 8 == .reg .r12 &&
    loadSym w860.S1.mem 0 40 8 == .lit 0 && loadSym w860.S1.mem 0 424 8 == .lit 0 &&
    loadSym w860.S1.mem 0 416 8 == .reg .rax && loadSym w860.S1.mem 0 408 8 == .reg .r12 &&
    writesWithin w860.S1 [(0, 40, 48), (0, 56, 72), (0, 144, 152), (0, 408, 432)] &&
    w860.S1.regions == [2400]) = true := by
  decide +kernel

theorem w872_ok : (keeps w872.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w872.S0.reg .rax == some (.lit 0) && w872.S0.reg .rsp == some (.ptr 0 32) && w872.S0.reg .r12 == some (.lit 0) &&
    w872.S0.reg .r13 == some (.lit 160) && loadSym w872.S0.mem 0 672 8 == .lit 32 &&
    loadSym w872.S0.mem 0 664 8 == .lit 0 && loadSym w872.S0.mem 0 1848 8 == .lit 18446744073709551615 &&
    loadSym w872.S0.mem 0 88 8 == .reg .r15 && loadSym w872.S0.mem 0 48 8 == .reg .rcx &&
    writesWithin w872.S0 [(0, 48, 56), (0, 88, 96), (0, 664, 680), (0, 1848, 1856)] && w872.S0.regions == [2400] &&
    keeps w872.S1 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w872.S1.reg .rax == some (.bin .add .W64 (.reg .rcx) (.lit 1)) &&
    w872.S1.reg .rbx == some (.bin .sub .W64 (.reg .r12) (.bin .add .W64 (.reg .rcx) (.lit 1))) &&
    w872.S1.reg .rdx == some (.ite (.cmp .ult .W64 (.bin .sub .W64 (.reg .r12) (.bin .add .W64 (.reg .rcx) (.lit 1)))
      (.lit 10)) (.bin .sub .W64 (.reg .r12) (.bin .add .W64 (.reg .rcx) (.lit 1))) (.lit 10)) &&
    w872.S1.reg .rsi == some (.bin .add .W64 (.load 0 120 8) (.bin .shl .W64 (.bin .add .W64 (.reg .rcx) (.lit 1)) (.lit
      4))) && w872.S1.reg .rdi == some (.ptr 0 1848) && w872.S1.reg .rsp == some (.ptr 0 24) &&
    w872.S1.reg .r12 == some (.ite (.cmp .ult .W64 (.bin .sub .W64 (.reg .r12) (.bin .add .W64 (.reg .rcx) (.lit 1)))
      (.lit 10)) (.bin .sub .W64 (.reg .r12) (.bin .add .W64 (.reg .rcx) (.lit 1))) (.lit 10)) &&
    w872.S1.reg .r13 == some (.ptr 0 1848) &&
    w872.S1.reg .r15 == some (.bin .add .W64 (.load 0 120 8) (.bin .shl .W64 (.bin .add .W64 (.reg .rcx) (.lit 1)) (.lit
      4))) && loadSym w872.S1.mem 0 24 8 == .retAddr && loadSym w872.S1.mem 0 88 8 == .reg .r15 &&
    loadSym w872.S1.mem 0 48 8 == .reg .rcx && writesWithin w872.S1 [(0, 24, 32), (0, 48, 56), (0, 88, 96)] &&
    w872.S1.regions == [2400]) = true := by
  decide +kernel

theorem w891_ok : (keeps w891.S0 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w891.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.reg .r12)) &&
    w891.S0.reg .rdx == some (.bin .sub .W64 (.reg .rbx) (.reg .r12)) &&
    w891.S0.reg .rsi == some (.bin .add .W64 (.reg .r15) (.bin .shl .W32 (.un .trunc .W32 (.reg .r12)) (.lit 4))) &&
    w891.S0.reg .rdi == some (.ptr 0 1872) && w891.S0.reg .rsp == some (.ptr 0 24) &&
    w891.S0.reg .r13 == some (.ptr 0 1848) && loadSym w891.S0.mem 0 24 8 == .retAddr &&
    writesWithin w891.S0 [(0, 24, 32)] && w891.S0.regions == [2400]) = true := by
  decide +kernel

theorem w898_ok : (keeps w898.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w898.S0.reg .rax == some (.ite (.not (.cmp .eq .W64 (.load 0 1848 8) (.lit 18446744073709551615))) (.ptr 0 1848)
      (.lit
      0)) && w898.S0.reg .rsp == some (.ptr 0 32) && w898.S0.reg .r12 == some (.lit 0) &&
    w898.S0.reg .r13 == some (.lit 160) && loadSym w898.S0.mem 0 672 8 == .lit 32 &&
loadSym w898.S0.mem 0 664 8 == .ite (.not (.cmp .eq .W64 (.load 0 1848 8) (.lit 18446744073709551615))) (.ptr 0 1848)
      (.lit 0) && loadSym w898.S0.mem 0 1896 8 == .reg .r12 &&
    writesWithin w898.S0 [(0, 664, 680), (0, 1896, 1904)] && w898.S0.regions == [2400]) = true := by
  decide +kernel

theorem w911_ok : (keeps w911.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w911.S0.reg .rbx == some (.bin .shr .W64 (.bin .and .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64 (.load 1 96 8)
      (.lit 1))) (.reg .r14)) (.lit 6)) && w911.S0.reg .rsp == some (.ptr 0 32) &&
    w911.S0.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (.bin .and .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64
      (.load 1 96 8) (.lit 1))) (.reg .r14)) (.lit 6)) (.reg .r12)) &&
    w911.S0.reg .r13 == some (.bin .add .W64 (.lit 24) (.reg .r13)) && w911.S0.mem == [] &&
    w911.S0.regions == [2400, 104, 408] && keeps w911.S1 [.rbp, .r11, .r15] &&
    w911.S1.reg .rbx == some (.bin .shr .W64 (.bin .and .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64 (.load 1 96 8)
      (.lit 1))) (.reg .r14)) (.lit 6)) && w911.S1.reg .rcx == some (.load 0 584 8) &&
    w911.S1.reg .rdx == some (.load 0 592 8) && w911.S1.reg .rsi == some (.load 0 608 8) &&
    w911.S1.reg .rdi == some (.load 0 616 8) && w911.S1.reg .rsp == some (.ptr 0 32) &&
    w911.S1.reg .r8 == some (.load 0 632 8) && w911.S1.reg .r9 == some (.load 0 640 8) &&
    w911.S1.reg .r10 == some (.lit 0) &&
    w911.S1.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (.bin .and .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64
      (.load 1 96 8) (.lit 1))) (.reg .r14)) (.lit 6)) (.reg .r12)) && w911.S1.reg .r13 == some (.ptr 0 896) &&
    w911.S1.reg .r14 == some (.ptr 0 192) && loadSym w911.S1.mem 0 1592 8 == .vlane (.un .low .W256 (.reg .mm0)) 3 &&
    loadSym w911.S1.mem 0 1584 8 == .vlane (.un .low .W256 (.reg .mm0)) 2 &&
    loadSym w911.S1.mem 0 1576 8 == .vlane (.un .low .W256 (.reg .mm0)) 1 &&
    loadSym w911.S1.mem 0 1568 8 == .vlane (.un .low .W256 (.reg .mm0)) 0 &&
    loadSym w911.S1.mem 0 1560 8 == .vlane (.un .low .W256 (.reg .mm0)) 3 &&
    loadSym w911.S1.mem 0 1552 8 == .vlane (.un .low .W256 (.reg .mm0)) 2 &&
    loadSym w911.S1.mem 0 1544 8 == .vlane (.un .low .W256 (.reg .mm0)) 1 &&
    loadSym w911.S1.mem 0 1536 8 == .vlane (.un .low .W256 (.reg .mm0)) 0 &&
    loadSym w911.S1.mem 0 1528 8 == .vlane (.un .low .W256 (.reg .mm0)) 3 &&
    loadSym w911.S1.mem 0 1520 8 == .vlane (.un .low .W256 (.reg .mm0)) 2 &&
    loadSym w911.S1.mem 0 1512 8 == .vlane (.un .low .W256 (.reg .mm0)) 1 &&
    loadSym w911.S1.mem 0 1504 8 == .vlane (.un .low .W256 (.reg .mm0)) 0 &&
    loadSym w911.S1.mem 0 1496 8 == .vlane (.un .low .W256 (.reg .mm0)) 3 &&
    loadSym w911.S1.mem 0 1488 8 == .vlane (.un .low .W256 (.reg .mm0)) 2 &&
    loadSym w911.S1.mem 0 1480 8 == .vlane (.un .low .W256 (.reg .mm0)) 1 &&
    loadSym w911.S1.mem 0 1472 8 == .vlane (.un .low .W256 (.reg .mm0)) 0 &&
    loadSym w911.S1.mem 0 1440 1 == .lit 0 &&
    writesWithin w911.S1 [(0, 680, 688), (0, 1440, 1441), (0, 1472, 1600)] && w911.S1.regions == [2400, 104, 408] &&
    keeps w911.S2 [.rbp, .r11, .r15] &&
    w911.S2.reg .rbx == some (.bin .shr .W64 (.bin .and .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64 (.load 1 96 8)
      (.lit 1))) (.reg .r14)) (.lit 6)) && w911.S2.reg .rcx == some (.load 0 584 8) &&
    w911.S2.reg .rdx == some (.load 0 592 8) && w911.S2.reg .rsi == some (.load 0 608 8) &&
    w911.S2.reg .rdi == some (.load 0 616 8) && w911.S2.reg .rsp == some (.ptr 0 32) &&
    w911.S2.reg .r8 == some (.load 0 632 8) && w911.S2.reg .r9 == some (.load 0 640 8) &&
    w911.S2.reg .r10 == some (.lit 0) &&
    w911.S2.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (.bin .and .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64
      (.load 1 96 8) (.lit 1))) (.reg .r14)) (.lit 6)) (.reg .r12)) && w911.S2.reg .r13 == some (.ptr 0 896) &&
    w911.S2.reg .r14 == some (.ptr 0 192) &&
    writesWithin w911.S2 [(0, 680, 688), (0, 1440, 1441), (0, 1472, 1600)] && w911.S2.regions == [2400, 104, 408] &&
    keeps w911.S3 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w911.S3.reg .rbx == some (.bin .shr .W64 (.bin .and .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64 (.load 1 96 8)
      (.lit 1))) (.reg .r14)) (.lit 6)) && w911.S3.reg .rsp == some (.ptr 0 32) &&
    w911.S3.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (.bin .and .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64
      (.load 1 96 8) (.lit 1))) (.reg .r14)) (.lit 6)) (.reg .r12)) &&
    w911.S3.reg .r13 == some (.bin .add .W64 (.lit 24) (.reg .r13)) &&
loadSym w911.S3.mem 2 400 8 == .bin .and .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64 (.load 1 96 8) (.lit 1)))
      (.reg .r14) && writesWithin w911.S3 [(2, 400, 408)] && w911.S3.regions == [2400, 104, 408] &&
    keeps w911.S4 [.rbp, .r11, .r15] &&
    w911.S4.reg .rbx == some (.bin .shr .W64 (.bin .and .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64 (.load 1 96 8)
      (.lit 1))) (.reg .r14)) (.lit 6)) && w911.S4.reg .rcx == some (.load 0 584 8) &&
    w911.S4.reg .rdx == some (.load 0 592 8) && w911.S4.reg .rsi == some (.load 0 608 8) &&
    w911.S4.reg .rdi == some (.load 0 616 8) && w911.S4.reg .rsp == some (.ptr 0 32) &&
    w911.S4.reg .r8 == some (.load 0 632 8) && w911.S4.reg .r9 == some (.load 0 640 8) &&
    w911.S4.reg .r10 == some (.lit 0) &&
    w911.S4.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (.bin .and .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64
      (.load 1 96 8) (.lit 1))) (.reg .r14)) (.lit 6)) (.reg .r12)) && w911.S4.reg .r13 == some (.ptr 0 896) &&
    w911.S4.reg .r14 == some (.ptr 0 192) && loadSym w911.S4.mem 0 1592 8 == .vlane (.un .low .W256 (.reg .mm0)) 3 &&
    loadSym w911.S4.mem 0 1584 8 == .vlane (.un .low .W256 (.reg .mm0)) 2 &&
    loadSym w911.S4.mem 0 1576 8 == .vlane (.un .low .W256 (.reg .mm0)) 1 &&
    loadSym w911.S4.mem 0 1568 8 == .vlane (.un .low .W256 (.reg .mm0)) 0 &&
    loadSym w911.S4.mem 0 1560 8 == .vlane (.un .low .W256 (.reg .mm0)) 3 &&
    loadSym w911.S4.mem 0 1552 8 == .vlane (.un .low .W256 (.reg .mm0)) 2 &&
    loadSym w911.S4.mem 0 1544 8 == .vlane (.un .low .W256 (.reg .mm0)) 1 &&
    loadSym w911.S4.mem 0 1536 8 == .vlane (.un .low .W256 (.reg .mm0)) 0 &&
    loadSym w911.S4.mem 0 1528 8 == .vlane (.un .low .W256 (.reg .mm0)) 3 &&
    loadSym w911.S4.mem 0 1520 8 == .vlane (.un .low .W256 (.reg .mm0)) 2 &&
    loadSym w911.S4.mem 0 1512 8 == .vlane (.un .low .W256 (.reg .mm0)) 1 &&
    loadSym w911.S4.mem 0 1504 8 == .vlane (.un .low .W256 (.reg .mm0)) 0 &&
    loadSym w911.S4.mem 0 1496 8 == .vlane (.un .low .W256 (.reg .mm0)) 3 &&
    loadSym w911.S4.mem 0 1488 8 == .vlane (.un .low .W256 (.reg .mm0)) 2 &&
    loadSym w911.S4.mem 0 1480 8 == .vlane (.un .low .W256 (.reg .mm0)) 1 &&
    loadSym w911.S4.mem 0 1472 8 == .vlane (.un .low .W256 (.reg .mm0)) 0 &&
    loadSym w911.S4.mem 0 1440 1 == .lit 0 &&
loadSym w911.S4.mem 2 400 8 == .bin .and .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64 (.load 1 96 8) (.lit 1)))
      (.reg .r14) && writesWithin w911.S4 [(0, 680, 688), (0, 1440, 1441), (0, 1472, 1600), (2, 400, 408)] &&
    w911.S4.regions == [2400, 104, 408] && keeps w911.S5 [.rbp, .r11, .r15] &&
    w911.S5.reg .rbx == some (.bin .shr .W64 (.bin .and .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64 (.load 1 96 8)
      (.lit 1))) (.reg .r14)) (.lit 6)) && w911.S5.reg .rcx == some (.load 0 584 8) &&
    w911.S5.reg .rdx == some (.load 0 592 8) && w911.S5.reg .rsi == some (.load 0 608 8) &&
    w911.S5.reg .rdi == some (.load 0 616 8) && w911.S5.reg .rsp == some (.ptr 0 32) &&
    w911.S5.reg .r8 == some (.load 0 632 8) && w911.S5.reg .r9 == some (.load 0 640 8) &&
    w911.S5.reg .r10 == some (.lit 0) &&
    w911.S5.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (.bin .and .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64
      (.load 1 96 8) (.lit 1))) (.reg .r14)) (.lit 6)) (.reg .r12)) && w911.S5.reg .r13 == some (.ptr 0 896) &&
    w911.S5.reg .r14 == some (.ptr 0 192) &&
loadSym w911.S5.mem 2 400 8 == .bin .and .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64 (.load 1 96 8) (.lit 1)))
      (.reg .r14) && writesWithin w911.S5 [(0, 680, 688), (0, 1440, 1441), (0, 1472, 1600), (2, 400, 408)] &&
    w911.S5.regions == [2400, 104, 408] &&
    keeps w911.S6 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w911.S6.reg .rbx == some (.bin .and .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64 (.load 1 96 8) (.lit 1))) (.reg
      .r14)) && w911.S6.reg .rsi == some (.lit 8) &&
    w911.S6.reg .rdi == some (.bin .shl .W64 (.bin .and .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64 (.load 1 96 8)
      (.lit 1))) (.reg .r14)) (.lit 4)) && w911.S6.reg .rsp == some (.ptr 0 24) &&
    loadSym w911.S6.mem 0 24 8 == .retAddr && loadSym w911.S6.mem 0 200 8 == .lit 0 &&
    loadSym w911.S6.mem 0 192 8 == .lit 0 && writesWithin w911.S6 [(0, 24, 32), (0, 192, 208)] &&
    w911.S6.regions == [2400, 104, 408]) = true := by
  decide +kernel

theorem w924_ok : (csOk w924.S0 && keeps w924.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w924.S0.reg .rsp == some (.ptr 0 32) && w924.S0.mem == [] && w924.S0.regions == [2400] &&
    keeps w924.S1 [.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w924.S1.reg .rax == some (.ptr 0 192) && w924.S1.reg .rdx == some (.ptr 0 704) &&
    w924.S1.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_22.sym)) &&
    w924.S1.reg .rdi == some (.reg .rbx) && w924.S1.reg .rsp == some (.ptr 0 24) &&
    w924.S1.reg .r15 == some (.reg .rax) && loadSym w924.S1.mem 0 24 8 == .retAddr &&
    loadSym w924.S1.mem 0 712 8 == .reg .rax && loadSym w924.S1.mem 0 704 8 == .ptr 0 192 &&
    writesWithin w924.S1 [(0, 24, 32), (0, 704, 720)] && w924.S1.regions == [2400]) = true := by
  decide +kernel

theorem w934_ok : (keeps w934.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w934.S0.reg .rbx == some (.bin .shr .W64 (.reg .rbx) (.lit 6)) && w934.S0.reg .rsp == some (.ptr 0 32) &&
    w934.S0.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (.reg .rbx) (.lit 6)) (.reg .r12)) &&
    w934.S0.reg .r13 == some (.bin .add .W64 (.lit 24) (.reg .r13)) && loadSym w934.S0.mem 1 400 8 == .reg .rbx &&
    loadSym w934.S0.mem 1 392 8 == .reg .r15 && loadSym w934.S0.mem 1 384 8 == .reg .rbx &&
    writesWithin w934.S0 [(1, 384, 408)] && w934.S0.regions == [2400, 408] && keeps w934.S1 [.rbp, .r11, .r15] &&
    w934.S1.reg .rbx == some (.bin .shr .W64 (.reg .rbx) (.lit 6)) && w934.S1.reg .rcx == some (.load 0 584 8) &&
    w934.S1.reg .rdx == some (.load 0 592 8) && w934.S1.reg .rsi == some (.load 0 608 8) &&
    w934.S1.reg .rdi == some (.load 0 616 8) && w934.S1.reg .rsp == some (.ptr 0 32) &&
    w934.S1.reg .r8 == some (.load 0 632 8) && w934.S1.reg .r9 == some (.load 0 640 8) &&
    w934.S1.reg .r10 == some (.lit 0) &&
    w934.S1.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (.reg .rbx) (.lit 6)) (.reg .r12)) &&
    w934.S1.reg .r13 == some (.ptr 0 896) && w934.S1.reg .r14 == some (.ptr 0 192) &&
    loadSym w934.S1.mem 0 1592 8 == .vlane (.un .low .W256 (.reg .mm0)) 3 &&
    loadSym w934.S1.mem 0 1584 8 == .vlane (.un .low .W256 (.reg .mm0)) 2 &&
    loadSym w934.S1.mem 0 1576 8 == .vlane (.un .low .W256 (.reg .mm0)) 1 &&
    loadSym w934.S1.mem 0 1568 8 == .vlane (.un .low .W256 (.reg .mm0)) 0 &&
    loadSym w934.S1.mem 0 1560 8 == .vlane (.un .low .W256 (.reg .mm0)) 3 &&
    loadSym w934.S1.mem 0 1552 8 == .vlane (.un .low .W256 (.reg .mm0)) 2 &&
    loadSym w934.S1.mem 0 1544 8 == .vlane (.un .low .W256 (.reg .mm0)) 1 &&
    loadSym w934.S1.mem 0 1536 8 == .vlane (.un .low .W256 (.reg .mm0)) 0 &&
    loadSym w934.S1.mem 0 1528 8 == .vlane (.un .low .W256 (.reg .mm0)) 3 &&
    loadSym w934.S1.mem 0 1520 8 == .vlane (.un .low .W256 (.reg .mm0)) 2 &&
    loadSym w934.S1.mem 0 1512 8 == .vlane (.un .low .W256 (.reg .mm0)) 1 &&
    loadSym w934.S1.mem 0 1504 8 == .vlane (.un .low .W256 (.reg .mm0)) 0 &&
    loadSym w934.S1.mem 0 1496 8 == .vlane (.un .low .W256 (.reg .mm0)) 3 &&
    loadSym w934.S1.mem 0 1488 8 == .vlane (.un .low .W256 (.reg .mm0)) 2 &&
    loadSym w934.S1.mem 0 1480 8 == .vlane (.un .low .W256 (.reg .mm0)) 1 &&
    loadSym w934.S1.mem 0 1472 8 == .vlane (.un .low .W256 (.reg .mm0)) 0 &&
    loadSym w934.S1.mem 0 1440 1 == .lit 0 && loadSym w934.S1.mem 1 400 8 == .reg .rbx &&
    loadSym w934.S1.mem 1 392 8 == .reg .r15 && loadSym w934.S1.mem 1 384 8 == .reg .rbx &&
    writesWithin w934.S1 [(0, 680, 688), (0, 1440, 1441), (0, 1472, 1600), (1, 384, 408)] &&
    w934.S1.regions == [2400, 408] && keeps w934.S2 [.rbp, .r11, .r15] &&
    w934.S2.reg .rbx == some (.bin .shr .W64 (.reg .rbx) (.lit 6)) && w934.S2.reg .rcx == some (.load 0 584 8) &&
    w934.S2.reg .rdx == some (.load 0 592 8) && w934.S2.reg .rsi == some (.load 0 608 8) &&
    w934.S2.reg .rdi == some (.load 0 616 8) && w934.S2.reg .rsp == some (.ptr 0 32) &&
    w934.S2.reg .r8 == some (.load 0 632 8) && w934.S2.reg .r9 == some (.load 0 640 8) &&
    w934.S2.reg .r10 == some (.lit 0) &&
    w934.S2.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (.reg .rbx) (.lit 6)) (.reg .r12)) &&
    w934.S2.reg .r13 == some (.ptr 0 896) && w934.S2.reg .r14 == some (.ptr 0 192) &&
    loadSym w934.S2.mem 1 400 8 == .reg .rbx && loadSym w934.S2.mem 1 392 8 == .reg .r15 &&
    loadSym w934.S2.mem 1 384 8 == .reg .rbx &&
    writesWithin w934.S2 [(0, 680, 688), (0, 1440, 1441), (0, 1472, 1600), (1, 384, 408)] &&
    w934.S2.regions == [2400, 408] && csOk w934.S3 && keeps w934.S3 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w934.S3.reg .rdi == some (.load 1 392 8) && w934.S3.reg .rsp == some (.ptr 0 24) &&
    loadSym w934.S3.mem 0 24 8 == .retAddr && writesWithin w934.S3 [(0, 24, 32)] &&
    w934.S3.regions == [2400, 408]) = true := by
  decide +kernel

end

end X86.Pilot.LeafBalanceW5
