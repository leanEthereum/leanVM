module

public import X86.Spec.Kit
public import X86.Code.F.Leaf_prove_balance
public meta import X86.Code.F.Leaf_prove_balance
public meta import X86.Sym
public import X86.Code.F.New_call_18

/-!
# `prove_balance`: walks `w231`, `w239`, `w254`, `w280`, `w287`, `w310`, `w336`, `w345`, `w376`, `w387`, `w392`,
`w404`

Walk `wI` starts at directive `I` of `Leaf_prove_balance`; the cuts are the loop heads, the frame's restores
and a join (`scripts/walkgen.py`). Region 0 is the frame (aligned to 32 bytes, its base 32 below RSP), or the
pushes and the return address in the entry and exit walks; further regions are the aliases each walk needs.
Each `wI_ok` decides the walk's leaves: registers, writes, regions.
-/

namespace X86.Pilot.LeafBalanceW2

open X86.Sym X86.Code.F.Leaf_prove_balance

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w231` from directive 231, `.LLeaf_prove_balance_18:`. -/
def S231 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w239` from directive 239, `.LLeaf_prove_balance_20:`; regions 1 at `.reg .r15`, 2 at `.bin .add .W64
(.load 0 144 8) (.bin .mul .W64 (.reg .r12) (.lit 8))`, 3 at `.bin .add .W64 (.load 0 136 8) (.bin .shl .W64
(.load 0 40 8) (.lit 4))`. -/
def S239 : SState := ((((init [2400, 80, 8, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r15) 1
    0).withAlias (.bin .add .W64 (.load 0 144 8) (.bin .mul .W64 (.reg .r12) (.lit 8))) 2 0).withAlias (.bin .add .W64
    (.load 0 136 8) (.bin .shl .W64 (.load 0 40 8) (.lit 4))) 3 0
/-- Walk `w254` from directive 254, `movq 168(%rsp), %rax`; regions 1 at `.bin .add .W64 (.load 0 200 8) (.bin
.shl .W64 (.load 0 40 8) (.lit 4))`. -/
def S254 : SState := ((init [2400, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.load 0 200 8)
    (.bin .shl .W64 (.load 0 40 8) (.lit 4))) 1 0
/-- Walk `w280` from directive 280, `addq $16, %rsp`; regions 1 at `.bin .add .W64 (.load 0 1256 8) (.bin .shl
.W64 (.load 0 1264 8) (.lit 6))`. -/
def S280 : SState := ((init [2400, 64] [(.rsp, .ptr 0 16)]).withAlign 0 5).withAlias (.bin .add .W64 (.load 0 1256 8)
    (.bin .shl .W64 (.load 0 1264 8) (.lit 6))) 1 0
/-- Walk `w287` from directive 287, `.LLeaf_prove_balance_27:`; regions 1 at `.bin .add .W64 (.load 0 1256 8)
(.bin .shl .W64 (.reg .rbx) (.lit 6))`. -/
def S287 : SState := ((init [2400, 64] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.load 0 1256 8)
    (.bin .shl .W64 (.reg .rbx) (.lit 6))) 1 0
/-- Walk `w310` from directive 310, `.LLeaf_prove_balance_31:`; regions 1 at `.reg .rax`. -/
def S310 : SState := ((init [2400, 8] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rax) 1 0
/-- Walk `w336` from directive 336, `movq %rax, %r15`. -/
def S336 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w345` from directive 345, `testq %rax, %rax`; regions 1 at `.reg .rax`, 2 at `.bin .add .W64 (.ptr 0 32)
(.bin .shl .W64 (.bin .add .W64 (.load 0 120 8) (.bin .mul .W64 (.load 0 120 8) (.lit 2))) (.lit 4))`. -/
def S345 : SState := (((init [2400, 16, 720] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rax) 1 0).withAlias
    (.bin .add .W64 (.ptr 0 32) (.bin .shl .W64 (.bin .add .W64 (.load 0 120 8) (.bin .mul .W64 (.load 0 120 8) (.lit
    2))) (.lit 4))) 2 0
/-- Walk `w376` from directive 376, `shlq $3, %r14`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin .shl .W64
(.bin .add .W64 (.load 0 120 8) (.bin .mul .W64 (.load 0 120 8) (.lit 2))) (.lit 4))`. -/
def S376 : SState := ((init [2400, 720] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.ptr 0 32)
    (.bin .shl .W64 (.bin .add .W64 (.load 0 120 8) (.bin .mul .W64 (.load 0 120 8) (.lit 2))) (.lit 4))) 1 0
/-- Walk `w387` from directive 387, `.LLeaf_prove_balance_39:`; regions 1 at `.reg .r13` -8, 2 at `.bin .add .W64
(.ptr 0 32) (.bin .shl .W64 (.bin .add .W64 (.load 0 120 8) (.bin .mul .W64 (.load 0 120 8) (.lit 2))) (.lit
4))`. -/
def S387 : SState := (((init [2400, 16, 720] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r13) 1 8).withAlias
    (.bin .add .W64 (.ptr 0 32) (.bin .shl .W64 (.bin .add .W64 (.load 0 120 8) (.bin .mul .W64 (.load 0 120 8) (.lit
    2))) (.lit 4))) 2 0
/-- Walk `w392` from directive 392, `.LLeaf_prove_balance_41:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin
.shl .W64 (.bin .add .W64 (.load 0 120 8) (.bin .mul .W64 (.load 0 120 8) (.lit 2))) (.lit 4))`. -/
def S392 : SState := ((init [2400, 720] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.ptr 0 32)
    (.bin .shl .W64 (.bin .add .W64 (.load 0 120 8) (.bin .mul .W64 (.load 0 120 8) (.lit 2))) (.lit 4))) 1 0
/-- Walk `w404` from directive 404, `.LLeaf_prove_balance_46:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin
.shl .W64 (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r13) (.lit 2))) (.lit 4))`. -/
def S404 : SState := ((init [2400, 720] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.ptr 0 32)
    (.bin .shl .W64 (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r13) (.lit 2))) (.lit 4))) 1 0

sym_walk w231 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 231 S231
sym_walk w239 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 239 S239
sym_walk w254 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 254 S254
sym_walk w280 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 280 S280
sym_walk w287 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 287 S287
sym_walk w310 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 310 S310
sym_walk w336 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 336 S336
sym_walk w345 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 345 S345
sym_walk w376 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 376 S376
sym_walk w387 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 387 S387
sym_walk w392 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 392 S392
sym_walk w404 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 404 S404

theorem w231_ok : (
    keeps w231.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w231.S0.reg .rsp == some (.ptr 0 32) && w231.S0.reg .r13 == some (.bin .sub .W64 (.reg .r13) (.lit 1)) &&
    w231.S0.mem == [] && w231.S0.regions == [2400] &&
    keeps w231.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w231.S1.reg .rdi == some (.lit 16) && w231.S1.reg .rsp == some (.ptr 0 24) &&
    w231.S1.reg .r13 == some (.bin .sub .W64 (.reg .r13) (.lit 1)) && loadSym w231.S1.mem 0 24 8 == .retAddr &&
    writesWithin w231.S1 [(0, 24, 32)] && w231.S1.regions == [2400] &&
    keeps w231.S2 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w231.S2.reg .rax == some (.bin .add .W64 (.lit 32) (.reg .rax)) && w231.S2.reg .rcx == some (.lit 0) &&
    w231.S2.reg .rsp == some (.ptr 0 32) && w231.S2.reg .r13 == some (.bin .sub .W64 (.reg .r13) (.lit 1)) &&
    w231.S2.mem == [] && w231.S2.regions == [2400] &&
    keeps w231.S3 [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w231.S3.reg .rcx == some (.bin .shl .W64 (.lit 1) (.reg .r13)) && w231.S3.reg .rsp == some (.ptr 0 32) &&
    w231.S3.reg .r12 == some (.lit 0) && w231.S3.reg .r15 == some (.load 0 128 8) &&
    loadSym w231.S3.mem 0 56 8 == .bin .shl .W64 (.lit 1) (.reg .r13) && writesWithin w231.S3 [(0, 56, 64)] &&
    w231.S3.regions == [2400]) = true := by
  decide +kernel

theorem w239_ok : (keeps w239.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w239.S0.reg .rsp == some (.ptr 0 32) && w239.S0.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w239.S0.reg .r15 == some (.bin .add .W64 (.lit 80) (.reg .r15)) && w239.S0.mem == [] &&
    w239.S0.regions == [2400, 80, 8, 16] &&
    keeps w239.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w239.S1.reg .rsp == some (.ptr 0 32) && w239.S1.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w239.S1.reg .r13 == some (.bin .sub .W64 (.reg .r13) (.lit 1)) &&
    w239.S1.reg .r15 == some (.bin .add .W64 (.lit 80) (.reg .r15)) && w239.S1.mem == [] &&
    w239.S1.regions == [2400, 80, 8, 16] &&
    keeps w239.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w239.S2.reg .rdi == some (.lit 16) && w239.S2.reg .rsp == some (.ptr 0 24) &&
    w239.S2.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w239.S2.reg .r13 == some (.bin .sub .W64 (.reg .r13) (.lit 1)) &&
    w239.S2.reg .r15 == some (.bin .add .W64 (.lit 80) (.reg .r15)) && loadSym w239.S2.mem 0 24 8 == .retAddr &&
    writesWithin w239.S2 [(0, 24, 32)] && w239.S2.regions == [2400, 80, 8, 16] &&
    keeps w239.S3 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w239.S3.reg .rax == some (.bin .add .W64 (.lit 32) (.reg .rax)) && w239.S3.reg .rcx == some (.lit 0) &&
    w239.S3.reg .rsp == some (.ptr 0 32) && w239.S3.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w239.S3.reg .r13 == some (.bin .sub .W64 (.reg .r13) (.lit 1)) &&
    w239.S3.reg .r15 == some (.bin .add .W64 (.lit 80) (.reg .r15)) && w239.S3.mem == [] &&
    w239.S3.regions == [2400, 80, 8, 16] && keeps w239.S4 [.rbp, .r10, .r11, .r12, .r15] &&
    w239.S4.reg .rax == some (.load 0 144 8) && w239.S4.reg .rbx == some (.load 2 0 8) &&
    w239.S4.reg .rcx == some (.load 0 64 8) && w239.S4.reg .rdx == some (.load 2 0 8) &&
    w239.S4.reg .rsi == some (.reg .r15) && w239.S4.reg .rdi == some (.ptr 0 432) &&
    w239.S4.reg .rsp == some (.ptr 0 8) && w239.S4.reg .r8 == some (.load 0 88 8) &&
    w239.S4.reg .r9 == some (.load 0 72 8) && w239.S4.reg .r13 == some (.load 1 72 8) &&
    w239.S4.reg .r14 == some (.reg .r13) && loadSym w239.S4.mem 0 8 8 == .retAddr &&
    loadSym w239.S4.mem 0 16 8 == .load 0 96 8 && loadSym w239.S4.mem 0 24 8 == .load 0 184 8 &&
    writesWithin w239.S4 [(0, 8, 32)] && w239.S4.regions == [2400, 80, 8, 16] &&
    keeps w239.S5 [.rbp, .r10, .r11, .r12, .r15] &&
    w239.S5.reg .rax == some (.bin .add .W64 (.load 2 0 8) (.load 0 56 8)) &&
    w239.S5.reg .rbx == some (.load 2 0 8) && w239.S5.reg .rcx == some (.load 0 64 8) &&
    w239.S5.reg .rdx == some (.load 2 0 8) && w239.S5.reg .rsi == some (.reg .r15) &&
    w239.S5.reg .rdi == some (.ptr 0 432) && w239.S5.reg .rsp == some (.ptr 0 8) &&
    w239.S5.reg .r8 == some (.load 0 88 8) && w239.S5.reg .r9 == some (.load 0 72 8) &&
    w239.S5.reg .r13 == some (.bin .add .W64 (.load 2 0 8) (.load 1 72 8)) && w239.S5.reg .r14 == some (.reg .r13) &&
    loadSym w239.S5.mem 0 8 8 == .retAddr && loadSym w239.S5.mem 0 16 8 == .load 0 96 8 &&
    loadSym w239.S5.mem 0 24 8 == .load 0 184 8 &&
    loadSym w239.S5.mem 0 208 8 == .bin .add .W64 (.load 0 40 8) (.lit 1) &&
    loadSym w239.S5.mem 0 40 8 == .bin .add .W64 (.load 0 40 8) (.lit 1) &&
    loadSym w239.S5.mem 3 8 8 == .bin .add .W64 (.load 2 0 8) (.load 0 56 8) &&
    loadSym w239.S5.mem 3 0 8 == .bin .add .W64 (.load 2 0 8) (.load 1 72 8) &&
    writesWithin w239.S5 [(0, 8, 32), (0, 40, 48), (0, 208, 216), (3, 0, 16)] &&
    w239.S5.regions == [2400, 80, 8, 16] &&
    keeps w239.S6 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w239.S6.reg .rax == some (.load 0 40 8) && w239.S6.reg .rbx == some (.load 2 0 8) &&
    w239.S6.reg .rdi == some (.ptr 0 192) && w239.S6.reg .rsp == some (.ptr 0 24) &&
    w239.S6.reg .r13 == some (.load 1 72 8) && w239.S6.reg .r14 == some (.reg .r13) &&
    loadSym w239.S6.mem 0 24 8 == .retAddr && writesWithin w239.S6 [(0, 24, 32)] &&
    w239.S6.regions == [2400, 80, 8, 16]) = true := by
  decide +kernel

theorem w254_ok : (keeps w254.S0 [.rbx, .rbp, .r10, .r11, .r12, .r14, .r15] &&
    w254.S0.reg .rax == some (.bin .add .W64 (.reg .rbx) (.load 0 56 8)) &&
    w254.S0.reg .rcx == some (.load 0 64 8) && w254.S0.reg .rdx == some (.reg .rbx) &&
    w254.S0.reg .rsi == some (.reg .r15) && w254.S0.reg .rdi == some (.ptr 0 432) &&
    w254.S0.reg .rsp == some (.ptr 0 8) && w254.S0.reg .r8 == some (.load 0 88 8) &&
    w254.S0.reg .r9 == some (.load 0 72 8) && w254.S0.reg .r13 == some (.bin .add .W64 (.reg .rbx) (.reg .r13)) &&
    loadSym w254.S0.mem 0 8 8 == .retAddr && loadSym w254.S0.mem 0 16 8 == .load 0 96 8 &&
    loadSym w254.S0.mem 0 24 8 == .load 0 184 8 &&
    loadSym w254.S0.mem 0 208 8 == .bin .add .W64 (.load 0 40 8) (.lit 1) &&
    loadSym w254.S0.mem 0 40 8 == .bin .add .W64 (.load 0 40 8) (.lit 1) &&
    loadSym w254.S0.mem 1 8 8 == .bin .add .W64 (.reg .rbx) (.load 0 56 8) &&
    loadSym w254.S0.mem 1 0 8 == .bin .add .W64 (.reg .rbx) (.reg .r13) &&
    loadSym w254.S0.mem 0 136 8 == .load 0 200 8 &&
    writesWithin w254.S0 [(0, 8, 32), (0, 40, 48), (0, 136, 144), (0, 208, 216), (1, 0, 16)] &&
    w254.S0.regions == [2400, 16]) = true := by
  decide +kernel

theorem w280_ok : (keeps w280.S0 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w280.S0.reg .rax == some (.load 0 1256 8) &&
    w280.S0.reg .rbx == some (.bin .add .W64 (.load 0 1264 8) (.lit 1)) &&
    w280.S0.reg .rcx == some (.bin .shl .W64 (.load 0 1264 8) (.lit 6)) && w280.S0.reg .rdx == some (.load 0 48 8) &&
    w280.S0.reg .rsp == some (.ptr 0 32) && w280.S0.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w280.S0.reg .r13 == some (.reg .r14) && w280.S0.reg .r15 == some (.bin .add .W64 (.lit 80) (.reg .r15)) &&
    loadSym w280.S0.mem 0 1264 8 == .bin .add .W64 (.load 0 1264 8) (.lit 1) &&
    loadSym w280.S0.mem 1 24 8 == .load 0 456 8 && loadSym w280.S0.mem 1 16 8 == .load 0 448 8 &&
    loadSym w280.S0.mem 1 8 8 == .load 0 440 8 && loadSym w280.S0.mem 1 0 8 == .load 0 432 8 &&
    loadSym w280.S0.mem 1 56 8 == .load 0 488 8 && loadSym w280.S0.mem 1 48 8 == .load 0 480 8 &&
    loadSym w280.S0.mem 1 40 8 == .load 0 472 8 && loadSym w280.S0.mem 1 32 8 == .load 0 464 8 &&
    writesWithin w280.S0 [(0, 1264, 1272), (1, 0, 64)] && w280.S0.regions == [2400, 64] &&
    keeps w280.S1 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] && w280.S1.reg .rax == some (.load 0 1256 8) &&
    w280.S1.reg .rbx == some (.bin .add .W64 (.load 0 1264 8) (.lit 1)) &&
    w280.S1.reg .rcx == some (.bin .shl .W64 (.load 0 1264 8) (.lit 6)) && w280.S1.reg .rdx == some (.load 0 48 8) &&
    w280.S1.reg .rsp == some (.ptr 0 32) && w280.S1.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w280.S1.reg .r13 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) &&
    w280.S1.reg .r15 == some (.bin .add .W64 (.lit 80) (.reg .r15)) &&
    loadSym w280.S1.mem 0 1264 8 == .bin .add .W64 (.load 0 1264 8) (.lit 1) &&
    loadSym w280.S1.mem 1 24 8 == .load 0 456 8 && loadSym w280.S1.mem 1 16 8 == .load 0 448 8 &&
    loadSym w280.S1.mem 1 8 8 == .load 0 440 8 && loadSym w280.S1.mem 1 0 8 == .load 0 432 8 &&
    loadSym w280.S1.mem 1 56 8 == .load 0 488 8 && loadSym w280.S1.mem 1 48 8 == .load 0 480 8 &&
    loadSym w280.S1.mem 1 40 8 == .load 0 472 8 && loadSym w280.S1.mem 1 32 8 == .load 0 464 8 &&
    writesWithin w280.S1 [(0, 1264, 1272), (1, 0, 64)] && w280.S1.regions == [2400, 64] &&
    keeps w280.S2 [.rsi, .rbp, .r8, .r9, .r10, .r11, .r14] && w280.S2.reg .rax == some (.load 0 1256 8) &&
    w280.S2.reg .rbx == some (.bin .add .W64 (.load 0 1264 8) (.lit 1)) &&
    w280.S2.reg .rcx == some (.bin .shl .W64 (.load 0 1264 8) (.lit 6)) && w280.S2.reg .rdx == some (.load 0 48 8) &&
    w280.S2.reg .rdi == some (.lit 16) && w280.S2.reg .rsp == some (.ptr 0 24) &&
    w280.S2.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w280.S2.reg .r13 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) &&
    w280.S2.reg .r15 == some (.bin .add .W64 (.lit 80) (.reg .r15)) && loadSym w280.S2.mem 0 24 8 == .retAddr &&
    loadSym w280.S2.mem 0 1264 8 == .bin .add .W64 (.load 0 1264 8) (.lit 1) &&
    loadSym w280.S2.mem 1 24 8 == .load 0 456 8 && loadSym w280.S2.mem 1 16 8 == .load 0 448 8 &&
    loadSym w280.S2.mem 1 8 8 == .load 0 440 8 && loadSym w280.S2.mem 1 0 8 == .load 0 432 8 &&
    loadSym w280.S2.mem 1 56 8 == .load 0 488 8 && loadSym w280.S2.mem 1 48 8 == .load 0 480 8 &&
    loadSym w280.S2.mem 1 40 8 == .load 0 472 8 && loadSym w280.S2.mem 1 32 8 == .load 0 464 8 &&
    writesWithin w280.S2 [(0, 24, 32), (0, 1264, 1272), (1, 0, 64)] && w280.S2.regions == [2400, 64] &&
    keeps w280.S3 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w280.S3.reg .rax == some (.bin .add .W64 (.lit 32) (.load 0 1256 8)) &&
    w280.S3.reg .rbx == some (.bin .add .W64 (.load 0 1264 8) (.lit 1)) && w280.S3.reg .rcx == some (.lit 0) &&
    w280.S3.reg .rdx == some (.load 0 48 8) && w280.S3.reg .rsp == some (.ptr 0 32) &&
    w280.S3.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w280.S3.reg .r13 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) &&
    w280.S3.reg .r15 == some (.bin .add .W64 (.lit 80) (.reg .r15)) &&
    loadSym w280.S3.mem 0 1264 8 == .bin .add .W64 (.load 0 1264 8) (.lit 1) &&
    loadSym w280.S3.mem 1 24 8 == .load 0 456 8 && loadSym w280.S3.mem 1 16 8 == .load 0 448 8 &&
    loadSym w280.S3.mem 1 8 8 == .load 0 440 8 && loadSym w280.S3.mem 1 0 8 == .load 0 432 8 &&
    loadSym w280.S3.mem 1 56 8 == .load 0 488 8 && loadSym w280.S3.mem 1 48 8 == .load 0 480 8 &&
    loadSym w280.S3.mem 1 40 8 == .load 0 472 8 && loadSym w280.S3.mem 1 32 8 == .load 0 464 8 &&
    writesWithin w280.S3 [(0, 1264, 1272), (1, 0, 64)] && w280.S3.regions == [2400, 64] &&
    keeps w280.S4 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w280.S4.reg .rbx == some (.load 0 1264 8) && w280.S4.reg .rdi == some (.ptr 0 1248) &&
    w280.S4.reg .rsp == some (.ptr 0 24) && w280.S4.reg .r13 == some (.reg .r14) &&
    loadSym w280.S4.mem 0 24 8 == .retAddr && writesWithin w280.S4 [(0, 24, 32)] &&
    w280.S4.regions == [2400, 64]) = true := by
  decide +kernel

theorem w287_ok : (keeps w287.S0 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w287.S0.reg .rax == some (.load 0 1256 8) && w287.S0.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w287.S0.reg .rcx == some (.bin .shl .W64 (.reg .rbx) (.lit 6)) && w287.S0.reg .rdx == some (.load 0 48 8) &&
    w287.S0.reg .rsp == some (.ptr 0 32) && w287.S0.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w287.S0.reg .r15 == some (.bin .add .W64 (.lit 80) (.reg .r15)) &&
    loadSym w287.S0.mem 0 1264 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w287.S0.mem 1 24 8 == .load 0 456 8 && loadSym w287.S0.mem 1 16 8 == .load 0 448 8 &&
    loadSym w287.S0.mem 1 8 8 == .load 0 440 8 && loadSym w287.S0.mem 1 0 8 == .load 0 432 8 &&
    loadSym w287.S0.mem 1 56 8 == .load 0 488 8 && loadSym w287.S0.mem 1 48 8 == .load 0 480 8 &&
    loadSym w287.S0.mem 1 40 8 == .load 0 472 8 && loadSym w287.S0.mem 1 32 8 == .load 0 464 8 &&
    writesWithin w287.S0 [(0, 1264, 1272), (1, 0, 64)] && w287.S0.regions == [2400, 64] &&
    keeps w287.S1 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] && w287.S1.reg .rax == some (.load 0 1256 8) &&
    w287.S1.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w287.S1.reg .rcx == some (.bin .shl .W64 (.reg .rbx) (.lit 6)) && w287.S1.reg .rdx == some (.load 0 48 8) &&
    w287.S1.reg .rsp == some (.ptr 0 32) && w287.S1.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w287.S1.reg .r13 == some (.bin .sub .W64 (.reg .r13) (.lit 1)) &&
    w287.S1.reg .r15 == some (.bin .add .W64 (.lit 80) (.reg .r15)) &&
    loadSym w287.S1.mem 0 1264 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w287.S1.mem 1 24 8 == .load 0 456 8 && loadSym w287.S1.mem 1 16 8 == .load 0 448 8 &&
    loadSym w287.S1.mem 1 8 8 == .load 0 440 8 && loadSym w287.S1.mem 1 0 8 == .load 0 432 8 &&
    loadSym w287.S1.mem 1 56 8 == .load 0 488 8 && loadSym w287.S1.mem 1 48 8 == .load 0 480 8 &&
    loadSym w287.S1.mem 1 40 8 == .load 0 472 8 && loadSym w287.S1.mem 1 32 8 == .load 0 464 8 &&
    writesWithin w287.S1 [(0, 1264, 1272), (1, 0, 64)] && w287.S1.regions == [2400, 64] &&
    keeps w287.S2 [.rsi, .rbp, .r8, .r9, .r10, .r11, .r14] && w287.S2.reg .rax == some (.load 0 1256 8) &&
    w287.S2.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w287.S2.reg .rcx == some (.bin .shl .W64 (.reg .rbx) (.lit 6)) && w287.S2.reg .rdx == some (.load 0 48 8) &&
    w287.S2.reg .rdi == some (.lit 16) && w287.S2.reg .rsp == some (.ptr 0 24) &&
    w287.S2.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w287.S2.reg .r13 == some (.bin .sub .W64 (.reg .r13) (.lit 1)) &&
    w287.S2.reg .r15 == some (.bin .add .W64 (.lit 80) (.reg .r15)) && loadSym w287.S2.mem 0 24 8 == .retAddr &&
    loadSym w287.S2.mem 0 1264 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w287.S2.mem 1 24 8 == .load 0 456 8 && loadSym w287.S2.mem 1 16 8 == .load 0 448 8 &&
    loadSym w287.S2.mem 1 8 8 == .load 0 440 8 && loadSym w287.S2.mem 1 0 8 == .load 0 432 8 &&
    loadSym w287.S2.mem 1 56 8 == .load 0 488 8 && loadSym w287.S2.mem 1 48 8 == .load 0 480 8 &&
    loadSym w287.S2.mem 1 40 8 == .load 0 472 8 && loadSym w287.S2.mem 1 32 8 == .load 0 464 8 &&
    writesWithin w287.S2 [(0, 24, 32), (0, 1264, 1272), (1, 0, 64)] && w287.S2.regions == [2400, 64] &&
    keeps w287.S3 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w287.S3.reg .rax == some (.bin .add .W64 (.lit 32) (.load 0 1256 8)) &&
    w287.S3.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) && w287.S3.reg .rcx == some (.lit 0) &&
    w287.S3.reg .rdx == some (.load 0 48 8) && w287.S3.reg .rsp == some (.ptr 0 32) &&
    w287.S3.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w287.S3.reg .r13 == some (.bin .sub .W64 (.reg .r13) (.lit 1)) &&
    w287.S3.reg .r15 == some (.bin .add .W64 (.lit 80) (.reg .r15)) &&
    loadSym w287.S3.mem 0 1264 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w287.S3.mem 1 24 8 == .load 0 456 8 && loadSym w287.S3.mem 1 16 8 == .load 0 448 8 &&
    loadSym w287.S3.mem 1 8 8 == .load 0 440 8 && loadSym w287.S3.mem 1 0 8 == .load 0 432 8 &&
    loadSym w287.S3.mem 1 56 8 == .load 0 488 8 && loadSym w287.S3.mem 1 48 8 == .load 0 480 8 &&
    loadSym w287.S3.mem 1 40 8 == .load 0 472 8 && loadSym w287.S3.mem 1 32 8 == .load 0 464 8 &&
    writesWithin w287.S3 [(0, 1264, 1272), (1, 0, 64)] && w287.S3.regions == [2400, 64]) = true := by
  decide +kernel

theorem w310_ok : (keeps w310.S0 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w310.S0.reg .rax == some (.bin .add .W64 (.lit 64) (.reg .rax)) &&
    w310.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) &&
    w310.S0.reg .rcx == some (.bin .add .W64 (.load 1 0 8) (.reg .rcx)) && w310.S0.reg .rsp == some (.ptr 0 32) &&
    w310.S0.mem == [] && w310.S0.regions == [2400, 8] &&
    keeps w310.S1 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w310.S1.reg .rax == some (.bin .merge .W8 (.ptr 0 1248) (.ite (.not (.cmp .eq .W64 (.bin .shr .W64 (.bin .add .W64
      (.lit 127) (.bin .add .W64 (.load 1 0 8) (.reg .rcx))) (.lit 60)) (.lit 0))) (.lit 1) (.lit 0))) &&
    w310.S1.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) &&
    w310.S1.reg .rdi == some (.bin .shl .W64 (.bin .and .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 127) (.bin .add .W64
      (.load 1 0 8) (.reg .rcx))) (.lit 3)) (.lit 18446744073709551600)) (.lit 7)) &&
    w310.S1.reg .rsp == some (.ptr 0 32) &&
    w310.S1.reg .r14 == some (.bin .and .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 127) (.bin .add .W64 (.load 1 0 8)
      (.reg .rcx))) (.lit 3)) (.lit 18446744073709551600)) && loadSym w310.S1.mem 0 1968 8 == .ptr 0 1248 &&
    loadSym w310.S1.mem 0 1600 8 == .bin .add .W64 (.load 1 0 8) (.reg .rcx) &&
    writesWithin w310.S1 [(0, 1600, 1608), (0, 1968, 1976)] && w310.S1.regions == [2400, 8] &&
    keeps w310.S2 [.rbp, .r8, .r9, .r10, .r11, .r12, .r13] && w310.S2.reg .rax == some (.ptr 0 1600) &&
    w310.S2.reg .rbx == some (.lit 0) && w310.S2.reg .rdx == some (.ptr 0 432) &&
    w310.S2.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_18.sym)) &&
    w310.S2.reg .rdi == some (.bin .and .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 127) (.bin .add .W64 (.load 1 0 8)
      (.reg .rcx))) (.lit 3)) (.lit 18446744073709551600)) && w310.S2.reg .rsp == some (.ptr 0 24) &&
    w310.S2.reg .r14 == some (.bin .and .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 127) (.bin .add .W64 (.load 1 0 8)
      (.reg .rcx))) (.lit 3)) (.lit 18446744073709551600)) && w310.S2.reg .r15 == some (.lit 8) &&
    loadSym w310.S2.mem 0 24 8 == .retAddr && loadSym w310.S2.mem 0 464 8 == .lit 8 &&
    loadSym w310.S2.mem 0 456 8 == .ptr 0 1600 && loadSym w310.S2.mem 0 448 8 == .load 0 160 8 &&
    loadSym w310.S2.mem 0 440 8 == .load 0 176 8 && loadSym w310.S2.mem 0 432 8 == .ptr 0 1968 &&
    loadSym w310.S2.mem 0 1968 8 == .ptr 0 1248 &&
    loadSym w310.S2.mem 0 1600 8 == .bin .add .W64 (.load 1 0 8) (.reg .rcx) &&
    writesWithin w310.S2 [(0, 24, 32), (0, 432, 472), (0, 1600, 1608), (0, 1968, 1976)] &&
    w310.S2.regions == [2400, 8] && keeps w310.S3 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w310.S3.reg .rax == some (.bin .merge .W8 (.ptr 0 1248) (.ite (.not (.cmp .eq .W64 (.bin .shr .W64 (.bin .add .W64
      (.lit 127) (.bin .add .W64 (.load 1 0 8) (.reg .rcx))) (.lit 60)) (.lit 0))) (.lit 1) (.lit 0))) &&
    w310.S3.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w310.S3.reg .rsi == some (.lit 8) &&
    w310.S3.reg .rdi == some (.bin .shl .W64 (.bin .and .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 127) (.bin .add .W64
      (.load 1 0 8) (.reg .rcx))) (.lit 3)) (.lit 18446744073709551600)) (.lit 7)) &&
    w310.S3.reg .rsp == some (.ptr 0 24) &&
    w310.S3.reg .r14 == some (.bin .and .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 127) (.bin .add .W64 (.load 1 0 8)
      (.reg .rcx))) (.lit 3)) (.lit 18446744073709551600)) && loadSym w310.S3.mem 0 24 8 == .retAddr &&
    loadSym w310.S3.mem 0 1968 8 == .ptr 0 1248 &&
    loadSym w310.S3.mem 0 1600 8 == .bin .add .W64 (.load 1 0 8) (.reg .rcx) &&
    writesWithin w310.S3 [(0, 24, 32), (0, 1600, 1608), (0, 1968, 1976)] &&
    w310.S3.regions == [2400, 8]) = true := by
  decide +kernel

theorem w336_ok : (keeps w336.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w336.S0.reg .rbx == some (.reg .r14) && w336.S0.reg .rsp == some (.ptr 0 32) &&
    w336.S0.reg .r15 == some (.reg .rax) && w336.S0.mem == [] && w336.S0.regions == [2400] &&
    keeps w336.S1 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] && w336.S1.reg .rax == some (.ptr 0 1600) &&
    w336.S1.reg .rbx == some (.reg .r14) && w336.S1.reg .rdx == some (.ptr 0 432) &&
    w336.S1.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_18.sym)) &&
    w336.S1.reg .rdi == some (.reg .r14) && w336.S1.reg .rsp == some (.ptr 0 24) &&
    w336.S1.reg .r15 == some (.reg .rax) && loadSym w336.S1.mem 0 24 8 == .retAddr &&
    loadSym w336.S1.mem 0 464 8 == .reg .rax && loadSym w336.S1.mem 0 456 8 == .ptr 0 1600 &&
    loadSym w336.S1.mem 0 448 8 == .load 0 160 8 && loadSym w336.S1.mem 0 440 8 == .load 0 176 8 &&
    loadSym w336.S1.mem 0 432 8 == .ptr 0 1968 && writesWithin w336.S1 [(0, 24, 32), (0, 432, 472)] &&
    w336.S1.regions == [2400]) = true := by
  decide +kernel

theorem w345_ok : (
    keeps w345.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w345.S0.reg .rsp == some (.ptr 0 32) && w345.S0.reg .r12 == some (.lit 0) && w345.S0.mem == [] &&
    w345.S0.regions == [2400, 16, 720] && keeps w345.S1 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w345.S1.reg .rax == some (.bin .shl .W64 (.bin .add .W64 (.load 0 120 8) (.bin .mul .W64 (.load 0 120 8) (.lit 2)))
      (.lit 4)) && w345.S1.reg .rbx == some (.lit 1) && w345.S1.reg .rcx == some (.load 0 208 8) &&
    w345.S1.reg .rsp == some (.ptr 0 32) && w345.S1.reg .r12 == some (.lit 0) &&
    w345.S1.reg .r13 == some (.bin .add .W64 (.load 0 120 8) (.lit 1)) && w345.S1.reg .r14 == some (.lit 1) &&
    w345.S1.reg .r15 == some (.load 0 112 8) && loadSym w345.S1.mem 2 712 8 == .load 0 208 8 &&
    loadSym w345.S1.mem 2 704 8 == .load 0 200 8 && loadSym w345.S1.mem 2 696 8 == .load 0 192 8 &&
    loadSym w345.S1.mem 2 688 8 == .lit 1 && loadSym w345.S1.mem 2 680 8 == .reg .rax &&
    loadSym w345.S1.mem 2 672 8 == .lit 1 && loadSym w345.S1.mem 0 200 8 == .load 0 200 8 &&
    loadSym w345.S1.mem 0 192 8 == .load 0 192 8 && loadSym w345.S1.mem 0 440 8 == .load 0 200 8 &&
    loadSym w345.S1.mem 0 432 8 == .load 0 192 8 && loadSym w345.S1.mem 0 448 8 == .load 0 208 8 &&
    loadSym w345.S1.mem 1 8 8 == .lit 0 && loadSym w345.S1.mem 1 0 8 == .lit 1 &&
    writesWithin w345.S1 [(0, 192, 208), (0, 432, 456), (1, 0, 16), (2, 672, 720)] &&
    w345.S1.regions == [2400, 16, 720] && keeps w345.S2 [.rbp, .r8, .r9, .r10, .r11] &&
    w345.S2.reg .rax == some (.bin .shl .W64 (.bin .add .W64 (.load 0 120 8) (.bin .mul .W64 (.load 0 120 8) (.lit 2)))
      (.lit 4)) && w345.S2.reg .rbx == some (.ptr 0 1968) && w345.S2.reg .rcx == some (.load 0 208 8) &&
    w345.S2.reg .rdx == some (.lit 144) && w345.S2.reg .rsi == some (.ptr 0 704) &&
    w345.S2.reg .rdi == some (.ptr 0 1968) && w345.S2.reg .rsp == some (.ptr 0 24) &&
    w345.S2.reg .r12 == some (.lit 0) && w345.S2.reg .r13 == some (.bin .add .W64 (.load 0 120 8) (.lit 1)) &&
    w345.S2.reg .r14 == some (.lit 1) && w345.S2.reg .r15 == some (.load 0 112 8) &&
    loadSym w345.S2.mem 0 24 8 == .retAddr && loadSym w345.S2.mem 2 712 8 == .load 0 208 8 &&
    loadSym w345.S2.mem 2 704 8 == .load 0 200 8 && loadSym w345.S2.mem 2 696 8 == .load 0 192 8 &&
    loadSym w345.S2.mem 2 688 8 == .lit 1 && loadSym w345.S2.mem 2 680 8 == .reg .rax &&
    loadSym w345.S2.mem 2 672 8 == .lit 1 && loadSym w345.S2.mem 0 200 8 == .load 0 200 8 &&
    loadSym w345.S2.mem 0 192 8 == .load 0 192 8 && loadSym w345.S2.mem 0 440 8 == .load 0 200 8 &&
    loadSym w345.S2.mem 0 432 8 == .load 0 192 8 && loadSym w345.S2.mem 0 448 8 == .load 0 208 8 &&
    loadSym w345.S2.mem 1 8 8 == .lit 0 && loadSym w345.S2.mem 1 0 8 == .lit 1 &&
    writesWithin w345.S2 [(0, 24, 32), (0, 192, 208), (0, 432, 456), (1, 0, 16), (2, 672, 720)] &&
    w345.S2.regions == [2400, 16, 720] && keeps w345.S3 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11] &&
    w345.S3.reg .rax == some (.load 0 208 8) && w345.S3.reg .rbx == some (.lit 1) &&
    w345.S3.reg .rdi == some (.load 0 1256 8) && w345.S3.reg .rsp == some (.ptr 0 24) &&
    w345.S3.reg .r12 == some (.lit 0) && w345.S3.reg .r13 == some (.load 0 120 8) &&
    w345.S3.reg .r14 == some (.lit 1) && w345.S3.reg .r15 == some (.reg .rax) &&
    loadSym w345.S3.mem 0 24 8 == .retAddr && loadSym w345.S3.mem 0 440 8 == .load 0 200 8 &&
    loadSym w345.S3.mem 0 432 8 == .load 0 192 8 && loadSym w345.S3.mem 0 448 8 == .load 0 208 8 &&
    loadSym w345.S3.mem 1 8 8 == .lit 0 && loadSym w345.S3.mem 1 0 8 == .lit 1 &&
    writesWithin w345.S3 [(0, 24, 32), (0, 432, 456), (1, 0, 16)] && w345.S3.regions == [2400, 16, 720]) = true := by
  decide +kernel

theorem w376_ok : (keeps w376.S0 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w376.S0.reg .rax == some (.bin .shl .W64 (.bin .add .W64 (.load 0 120 8) (.bin .mul .W64 (.load 0 120 8) (.lit 2)))
      (.lit 4)) && w376.S0.reg .rbx == some (.bin .shl .W64 (.reg .rbx) (.lit 3)) &&
    w376.S0.reg .rcx == some (.load 0 208 8) && w376.S0.reg .rsp == some (.ptr 0 32) &&
    w376.S0.reg .r12 == some (.lit 0) && w376.S0.reg .r13 == some (.bin .add .W64 (.load 0 120 8) (.lit 1)) &&
    w376.S0.reg .r14 == some (.bin .shl .W64 (.reg .r14) (.lit 3)) && w376.S0.reg .r15 == some (.load 0 112 8) &&
    loadSym w376.S0.mem 1 712 8 == .load 0 208 8 && loadSym w376.S0.mem 1 704 8 == .load 0 200 8 &&
    loadSym w376.S0.mem 1 696 8 == .load 0 192 8 &&
    loadSym w376.S0.mem 1 688 8 == .bin .shl .W64 (.reg .r14) (.lit 3) && loadSym w376.S0.mem 1 680 8 == .reg .r15 &&
    loadSym w376.S0.mem 1 672 8 == .bin .shl .W64 (.reg .rbx) (.lit 3) &&
    loadSym w376.S0.mem 0 200 8 == .load 0 200 8 && loadSym w376.S0.mem 0 192 8 == .load 0 192 8 &&
    loadSym w376.S0.mem 0 448 8 == .load 0 208 8 && loadSym w376.S0.mem 0 440 8 == .load 0 200 8 &&
    loadSym w376.S0.mem 0 432 8 == .load 0 192 8 &&
    writesWithin w376.S0 [(0, 192, 208), (0, 432, 456), (1, 672, 720)] && w376.S0.regions == [2400, 720] &&
    keeps w376.S1 [.rbp, .r8, .r9, .r10, .r11] &&
    w376.S1.reg .rax == some (.bin .shl .W64 (.bin .add .W64 (.load 0 120 8) (.bin .mul .W64 (.load 0 120 8) (.lit 2)))
      (.lit 4)) && w376.S1.reg .rbx == some (.ptr 0 1968) && w376.S1.reg .rcx == some (.load 0 208 8) &&
    w376.S1.reg .rdx == some (.lit 144) && w376.S1.reg .rsi == some (.ptr 0 704) &&
    w376.S1.reg .rdi == some (.ptr 0 1968) && w376.S1.reg .rsp == some (.ptr 0 24) &&
    w376.S1.reg .r12 == some (.lit 0) && w376.S1.reg .r13 == some (.bin .add .W64 (.load 0 120 8) (.lit 1)) &&
    w376.S1.reg .r14 == some (.bin .shl .W64 (.reg .r14) (.lit 3)) && w376.S1.reg .r15 == some (.load 0 112 8) &&
    loadSym w376.S1.mem 0 24 8 == .retAddr && loadSym w376.S1.mem 1 712 8 == .load 0 208 8 &&
    loadSym w376.S1.mem 1 704 8 == .load 0 200 8 && loadSym w376.S1.mem 1 696 8 == .load 0 192 8 &&
    loadSym w376.S1.mem 1 688 8 == .bin .shl .W64 (.reg .r14) (.lit 3) && loadSym w376.S1.mem 1 680 8 == .reg .r15 &&
    loadSym w376.S1.mem 1 672 8 == .bin .shl .W64 (.reg .rbx) (.lit 3) &&
    loadSym w376.S1.mem 0 200 8 == .load 0 200 8 && loadSym w376.S1.mem 0 192 8 == .load 0 192 8 &&
    loadSym w376.S1.mem 0 448 8 == .load 0 208 8 && loadSym w376.S1.mem 0 440 8 == .load 0 200 8 &&
    loadSym w376.S1.mem 0 432 8 == .load 0 192 8 &&
    writesWithin w376.S1 [(0, 24, 32), (0, 192, 208), (0, 432, 456), (1, 672, 720)] &&
    w376.S1.regions == [2400, 720] && keeps w376.S2 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r15] &&
    w376.S2.reg .rax == some (.load 0 208 8) && w376.S2.reg .rbx == some (.bin .shl .W64 (.reg .rbx) (.lit 3)) &&
    w376.S2.reg .rdi == some (.load 0 1256 8) && w376.S2.reg .rsp == some (.ptr 0 24) &&
    w376.S2.reg .r12 == some (.lit 0) && w376.S2.reg .r13 == some (.load 0 120 8) &&
    w376.S2.reg .r14 == some (.bin .shl .W64 (.reg .r14) (.lit 3)) && loadSym w376.S2.mem 0 24 8 == .retAddr &&
    loadSym w376.S2.mem 0 448 8 == .load 0 208 8 && loadSym w376.S2.mem 0 440 8 == .load 0 200 8 &&
    loadSym w376.S2.mem 0 432 8 == .load 0 192 8 && writesWithin w376.S2 [(0, 24, 32), (0, 432, 456)] &&
    w376.S2.regions == [2400, 720] && keeps w376.S3 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r15] &&
    w376.S3.reg .rax == some (.load 0 208 8) && w376.S3.reg .rbx == some (.bin .shl .W64 (.reg .rbx) (.lit 3)) &&
    w376.S3.reg .rsp == some (.ptr 0 32) && w376.S3.reg .r12 == some (.load 0 1264 8) &&
    w376.S3.reg .r13 == some (.bin .add .W64 (.lit 8) (.load 0 1256 8)) &&
    w376.S3.reg .r14 == some (.bin .shl .W64 (.reg .r14) (.lit 3)) && loadSym w376.S3.mem 0 448 8 == .load 0 208 8 &&
    loadSym w376.S3.mem 0 440 8 == .load 0 200 8 && loadSym w376.S3.mem 0 432 8 == .load 0 192 8 &&
    writesWithin w376.S3 [(0, 432, 456)] && w376.S3.regions == [2400, 720]) = true := by
  decide +kernel

theorem w387_ok : (keeps w387.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w387.S0.reg .rsp == some (.ptr 0 32) && w387.S0.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.lit 1)) &&
    w387.S0.reg .r13 == some (.bin .add .W64 (.lit 64) (.reg .r13)) && w387.S0.mem == [] &&
    w387.S0.regions == [2400, 16, 720] && keeps w387.S1 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w387.S1.reg .rax == some (.bin .shl .W64 (.bin .add .W64 (.load 0 120 8) (.bin .mul .W64 (.load 0 120 8) (.lit 2)))
      (.lit 4)) && w387.S1.reg .rcx == some (.load 0 448 8) && w387.S1.reg .rsp == some (.ptr 0 32) &&
    w387.S1.reg .r12 == some (.lit 0) && w387.S1.reg .r13 == some (.bin .add .W64 (.load 0 120 8) (.lit 1)) &&
    w387.S1.reg .r15 == some (.load 0 112 8) && loadSym w387.S1.mem 2 712 8 == .load 0 448 8 &&
    loadSym w387.S1.mem 2 704 8 == .load 0 440 8 && loadSym w387.S1.mem 2 696 8 == .load 0 432 8 &&
    loadSym w387.S1.mem 2 688 8 == .reg .r14 && loadSym w387.S1.mem 2 680 8 == .reg .r15 &&
    loadSym w387.S1.mem 2 672 8 == .reg .rbx && loadSym w387.S1.mem 0 200 8 == .load 0 440 8 &&
    loadSym w387.S1.mem 0 192 8 == .load 0 432 8 && writesWithin w387.S1 [(0, 192, 208), (2, 672, 720)] &&
    w387.S1.regions == [2400, 16, 720] && keeps w387.S2 [.rbp, .r8, .r9, .r10, .r11, .r14] &&
    w387.S2.reg .rax == some (.bin .shl .W64 (.bin .add .W64 (.load 0 120 8) (.bin .mul .W64 (.load 0 120 8) (.lit 2)))
      (.lit 4)) && w387.S2.reg .rbx == some (.ptr 0 1968) && w387.S2.reg .rcx == some (.load 0 448 8) &&
    w387.S2.reg .rdx == some (.lit 144) && w387.S2.reg .rsi == some (.ptr 0 704) &&
    w387.S2.reg .rdi == some (.ptr 0 1968) && w387.S2.reg .rsp == some (.ptr 0 24) &&
    w387.S2.reg .r12 == some (.lit 0) && w387.S2.reg .r13 == some (.bin .add .W64 (.load 0 120 8) (.lit 1)) &&
    w387.S2.reg .r15 == some (.load 0 112 8) && loadSym w387.S2.mem 0 24 8 == .retAddr &&
    loadSym w387.S2.mem 2 712 8 == .load 0 448 8 && loadSym w387.S2.mem 2 704 8 == .load 0 440 8 &&
    loadSym w387.S2.mem 2 696 8 == .load 0 432 8 && loadSym w387.S2.mem 2 688 8 == .reg .r14 &&
    loadSym w387.S2.mem 2 680 8 == .reg .r15 && loadSym w387.S2.mem 2 672 8 == .reg .rbx &&
    loadSym w387.S2.mem 0 200 8 == .load 0 440 8 && loadSym w387.S2.mem 0 192 8 == .load 0 432 8 &&
    writesWithin w387.S2 [(0, 24, 32), (0, 192, 208), (2, 672, 720)] && w387.S2.regions == [2400, 16, 720] &&
    keeps w387.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w387.S3.reg .rdi == some (.load 0 1256 8) && w387.S3.reg .rsp == some (.ptr 0 24) &&
    w387.S3.reg .r12 == some (.lit 0) && w387.S3.reg .r13 == some (.load 0 120 8) &&
    loadSym w387.S3.mem 0 24 8 == .retAddr && writesWithin w387.S3 [(0, 24, 32)] &&
    w387.S3.regions == [2400, 16, 720] && csOk w387.S4 &&
    keeps w387.S4 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w387.S4.reg .rdi == some (.load 1 8 8) &&
    w387.S4.reg .rsp == some (.ptr 0 24) && loadSym w387.S4.mem 0 24 8 == .retAddr &&
    writesWithin w387.S4 [(0, 24, 32)] && w387.S4.regions == [2400, 16, 720]) = true := by
  decide +kernel

theorem w392_ok : (keeps w392.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w392.S0.reg .rsp == some (.ptr 0 32) && w392.S0.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.lit 1)) &&
    w392.S0.reg .r13 == some (.bin .add .W64 (.lit 64) (.reg .r13)) && w392.S0.mem == [] &&
    w392.S0.regions == [2400, 720] && keeps w392.S1 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w392.S1.reg .rax == some (.bin .shl .W64 (.bin .add .W64 (.load 0 120 8) (.bin .mul .W64 (.load 0 120 8) (.lit 2)))
      (.lit 4)) && w392.S1.reg .rcx == some (.load 0 448 8) && w392.S1.reg .rsp == some (.ptr 0 32) &&
    w392.S1.reg .r12 == some (.lit 0) && w392.S1.reg .r13 == some (.bin .add .W64 (.load 0 120 8) (.lit 1)) &&
    w392.S1.reg .r15 == some (.load 0 112 8) && loadSym w392.S1.mem 1 712 8 == .load 0 448 8 &&
    loadSym w392.S1.mem 1 704 8 == .load 0 440 8 && loadSym w392.S1.mem 1 696 8 == .load 0 432 8 &&
    loadSym w392.S1.mem 1 688 8 == .reg .r14 && loadSym w392.S1.mem 1 680 8 == .reg .r15 &&
    loadSym w392.S1.mem 1 672 8 == .reg .rbx && loadSym w392.S1.mem 0 200 8 == .load 0 440 8 &&
    loadSym w392.S1.mem 0 192 8 == .load 0 432 8 && writesWithin w392.S1 [(0, 192, 208), (1, 672, 720)] &&
    w392.S1.regions == [2400, 720] && keeps w392.S2 [.rbp, .r8, .r9, .r10, .r11, .r14] &&
    w392.S2.reg .rax == some (.bin .shl .W64 (.bin .add .W64 (.load 0 120 8) (.bin .mul .W64 (.load 0 120 8) (.lit 2)))
      (.lit 4)) && w392.S2.reg .rbx == some (.ptr 0 1968) && w392.S2.reg .rcx == some (.load 0 448 8) &&
    w392.S2.reg .rdx == some (.lit 144) && w392.S2.reg .rsi == some (.ptr 0 704) &&
    w392.S2.reg .rdi == some (.ptr 0 1968) && w392.S2.reg .rsp == some (.ptr 0 24) &&
    w392.S2.reg .r12 == some (.lit 0) && w392.S2.reg .r13 == some (.bin .add .W64 (.load 0 120 8) (.lit 1)) &&
    w392.S2.reg .r15 == some (.load 0 112 8) && loadSym w392.S2.mem 0 24 8 == .retAddr &&
    loadSym w392.S2.mem 1 712 8 == .load 0 448 8 && loadSym w392.S2.mem 1 704 8 == .load 0 440 8 &&
    loadSym w392.S2.mem 1 696 8 == .load 0 432 8 && loadSym w392.S2.mem 1 688 8 == .reg .r14 &&
    loadSym w392.S2.mem 1 680 8 == .reg .r15 && loadSym w392.S2.mem 1 672 8 == .reg .rbx &&
    loadSym w392.S2.mem 0 200 8 == .load 0 440 8 && loadSym w392.S2.mem 0 192 8 == .load 0 432 8 &&
    writesWithin w392.S2 [(0, 24, 32), (0, 192, 208), (1, 672, 720)] && w392.S2.regions == [2400, 720] &&
    keeps w392.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w392.S3.reg .rdi == some (.load 0 1256 8) && w392.S3.reg .rsp == some (.ptr 0 24) &&
    w392.S3.reg .r12 == some (.lit 0) && w392.S3.reg .r13 == some (.load 0 120 8) &&
    loadSym w392.S3.mem 0 24 8 == .retAddr && writesWithin w392.S3 [(0, 24, 32)] &&
    w392.S3.regions == [2400, 720]) = true := by
  decide +kernel

theorem w404_ok : (keeps w404.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w404.S0.reg .rax == some (.bin .shl .W64 (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r13) (.lit 2))) (.lit
      4))
      && w404.S0.reg .rcx == some (.load 0 448 8) && w404.S0.reg .rsp == some (.ptr 0 32) &&
    w404.S0.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w404.S0.reg .r15 == some (.load 0 112 8) &&
    loadSym w404.S0.mem 1 712 8 == .load 0 448 8 && loadSym w404.S0.mem 1 704 8 == .load 0 440 8 &&
    loadSym w404.S0.mem 1 696 8 == .load 0 432 8 && loadSym w404.S0.mem 1 688 8 == .reg .r14 &&
    loadSym w404.S0.mem 1 680 8 == .reg .r15 && loadSym w404.S0.mem 1 672 8 == .reg .rbx &&
    loadSym w404.S0.mem 0 200 8 == .load 0 440 8 && loadSym w404.S0.mem 0 192 8 == .load 0 432 8 &&
    writesWithin w404.S0 [(0, 192, 208), (1, 672, 720)] && w404.S0.regions == [2400, 720] &&
    keeps w404.S1 [.rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w404.S1.reg .rax == some (.bin .shl .W64 (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r13) (.lit 2))) (.lit
      4))
      && w404.S1.reg .rbx == some (.ptr 0 1968) && w404.S1.reg .rcx == some (.load 0 448 8) &&
    w404.S1.reg .rdx == some (.lit 144) && w404.S1.reg .rsi == some (.ptr 0 704) &&
    w404.S1.reg .rdi == some (.ptr 0 1968) && w404.S1.reg .rsp == some (.ptr 0 24) &&
    w404.S1.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w404.S1.reg .r15 == some (.load 0 112 8) &&
    loadSym w404.S1.mem 0 24 8 == .retAddr && loadSym w404.S1.mem 1 712 8 == .load 0 448 8 &&
    loadSym w404.S1.mem 1 704 8 == .load 0 440 8 && loadSym w404.S1.mem 1 696 8 == .load 0 432 8 &&
    loadSym w404.S1.mem 1 688 8 == .reg .r14 && loadSym w404.S1.mem 1 680 8 == .reg .r15 &&
    loadSym w404.S1.mem 1 672 8 == .reg .rbx && loadSym w404.S1.mem 0 200 8 == .load 0 440 8 &&
    loadSym w404.S1.mem 0 192 8 == .load 0 432 8 &&
    writesWithin w404.S1 [(0, 24, 32), (0, 192, 208), (1, 672, 720)] && w404.S1.regions == [2400, 720]) = true := by
  decide +kernel

end

end X86.Pilot.LeafBalanceW2
