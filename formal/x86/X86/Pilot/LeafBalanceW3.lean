module

public import X86.Spec.Kit
public import X86.Code.F.Leaf_prove_balance
public meta import X86.Code.F.Leaf_prove_balance
public meta import X86.Sym
public import X86.Code.F.New_call_17

/-!
# `prove_balance`: walks `w425`, `w437`, `w452`, `w460`, `w482`, `w490`, `w505`, `w518`, `w545`, `w571`, `w584`,
`w589`

Walk `wI` starts at directive `I` of `Leaf_prove_balance`; the cuts are the loop heads, the frame's restores
and a join (`scripts/walkgen.py`). Region 0 is the frame (aligned to 32 bytes, its base 32 below RSP), or the
pushes and the return address in the entry and exit walks; further regions are the aliases each walk needs.
Each `wI_ok` decides the walk's leaves: registers, writes, regions.
-/

namespace X86.Pilot.LeafBalanceW3

open X86.Sym X86.Code.F.Leaf_prove_balance

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w425` from directive 425, `movq 16(%rbx), %rax`. -/
def S425 : SState := (init [2400] [(.rbx, .ptr 0 1968), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w437` from directive 437, `.LLeaf_prove_balance_48:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.reg
.rcx)`. -/
def S437 : SState := ((init [2400, 1944] [(.rbx, .ptr 0 1968), (.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add
    .W64 (.ptr 0 32) (.reg .rcx)) 1 0
/-- Walk `w452` from directive 452, `movq 80(%rsp), %rax`. -/
def S452 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w460` from directive 460, `.LLeaf_prove_balance_52:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.reg
.rax)`. -/
def S460 : SState := ((init [2400, 720] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.ptr 0 32)
    (.reg .rax)) 1 0
/-- Walk `w482` from directive 482, `jmp .LLeaf_prove_balance_56`. -/
def S482 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w490` from directive 490, `testq %rax, %rax`. -/
def S490 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w505` from directive 505, `vmovups 160(%rsp), %ymm0`; regions 1 at `.reg .r13`, 2 at `.bin .add .W64
(.ptr 0 32) (.bin .mul .W64 (.bin .add .W64 (.load 0 168 8) (.bin .mul .W64 (.load 0 168 8) (.lit 2))) (.lit
8))`. -/
def S505 : SState := (((init [2400, 48, 424] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r13) 1 0).withAlias
    (.bin .add .W64 (.ptr 0 32) (.bin .mul .W64 (.bin .add .W64 (.load 0 168 8) (.bin .mul .W64 (.load 0 168 8) (.lit
    2))) (.lit 8))) 2 0
/-- Walk `w518` from directive 518, `.LLeaf_prove_balance_59:`; regions 1 at `.bin .add .W64 (.reg .r13) (.reg
.r14)`. -/
def S518 : SState := ((init [2400, 48] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.reg .r13) (.reg
    .r14)) 1 0
/-- Walk `w545` from directive 545, `testq %rax, %rax`. -/
def S545 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w571` from directive 571, `shlq $3, %r12`. -/
def S571 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w584` from directive 584, `movq 24(%rsp), %rbx`; regions 1 at `.bin .add .W64 (.reg .r14) (.reg .r13)`,
2 at `.bin .add .W64 (.ptr 0 32) (.bin .mul .W64 (.bin .add .W64 (.load 0 168 8) (.bin .mul .W64 (.load 0 168
8) (.lit 2))) (.lit 8))`. -/
def S584 : SState := (((init [2400, 96, 424] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.reg .r14)
    (.reg .r13)) 1 0).withAlias (.bin .add .W64 (.ptr 0 32) (.bin .mul .W64 (.bin .add .W64 (.load 0 168 8) (.bin .mul
    .W64 (.load 0 168 8) (.lit 2))) (.lit 8))) 2 0
/-- Walk `w589` from directive 589, `movq 1224(%rsp), %r13`; regions 1 at `.bin .add .W64 (.reg .r14) (.load 0
1256 8)`, 2 at `.bin .add .W64 (.ptr 0 32) (.bin .mul .W64 (.bin .add .W64 (.load 0 168 8) (.bin .mul .W64
(.load 0 168 8) (.lit 2))) (.lit 8))`. -/
def S589 : SState := (((init [2400, 96, 424] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.reg .r14)
    (.load 0 1256 8)) 1 0).withAlias (.bin .add .W64 (.ptr 0 32) (.bin .mul .W64 (.bin .add .W64 (.load 0 168 8) (.bin
    .mul .W64 (.load 0 168 8) (.lit 2))) (.lit 8))) 2 0

sym_walk w425 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 425 S425
sym_walk w437 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 437 S437
sym_walk w452 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 452 S452
sym_walk w460 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 460 S460
sym_walk w482 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 482 S482
sym_walk w490 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 490 S490
sym_walk w505 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 505 S505
sym_walk w518 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 518 S518
sym_walk w545 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 545 S545
sym_walk w571 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 571 S571
sym_walk w584 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 584 S584
sym_walk w589 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 589 S589

theorem w425_ok : (keeps w425.S0 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w425.S0.reg .rax == some (.bin .shl .W64 (.lit 1) (.ite (.not (.cmp .ult .W64 (.load 0 1984 8) (.lit 2))) (.bin .sub
      .W64 (.lit 64) (.un .lzcnt .W64 (.bin .add .W64 (.load 0 1984 8) (.lit 18446744073709551615)))) (.lit 0))) &&
    w425.S0.reg .rbx == some (.ptr 0 1968) && w425.S0.reg .rcx == some (.lit 16) &&
    w425.S0.reg .rdx == some (.bin .sub .W64 (.lit 64) (.un .lzcnt .W64 (.bin .add .W64 (.load 0 1984 8) (.lit
      18446744073709551615)))) && w425.S0.reg .rsp == some (.ptr 0 32) &&
loadSym w425.S0.mem 0 112 8 == .ite (.not (.cmp .ult .W64 (.load 0 1984 8) (.lit 2))) (.bin .sub .W64 (.lit 64) (.un
      .lzcnt .W64 (.bin .add .W64 (.load 0 1984 8) (.lit 18446744073709551615)))) (.lit 0) &&
    writesWithin w425.S0 [(0, 112, 120)] && w425.S0.regions == [2400]) = true := by
  decide +kernel

theorem w437_ok : (keeps w437.S0 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w437.S0.reg .rbx == some (.lit 1152921504606846975) && w437.S0.reg .rdx == some (.lit 144) &&
    w437.S0.reg .rsi == some (.ptr 0 1968) && w437.S0.reg .rdi == some (.ptr 0 704) &&
    w437.S0.reg .rsp == some (.ptr 0 24) && loadSym w437.S0.mem 0 24 8 == .retAddr &&
    writesWithin w437.S0 [(0, 24, 32)] && w437.S0.regions == [2400, 1944] &&
    keeps w437.S1 [.rax, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w437.S1.reg .rbx == some (.ptr 0 1968) && w437.S1.reg .rcx == some (.bin .add .W64 (.lit 48) (.reg .rcx)) &&
    w437.S1.reg .rdx == some (.bin .sub .W64 (.load 1 1936 8) (.lit 1)) && w437.S1.reg .rsp == some (.ptr 0 32) &&
    w437.S1.mem == [] && w437.S1.regions == [2400, 1944]) = true := by
  decide +kernel

theorem w452_ok : (keeps w452.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w452.S0.reg .rax == some (.lit 0) && w452.S0.reg .rcx == some (.ptr 0 752) &&
    w452.S0.reg .rdx == some (.bin .add .W64 (.reg .rbx) (.lit 18446744073709551489)) &&
    w452.S0.reg .rsp == some (.ptr 0 32) && w452.S0.reg .r15 == some (.lit 0) &&
    loadSym w452.S0.mem 0 648 8 == .bin .add .W64 (.reg .rbx) (.lit 18446744073709551489) &&
    loadSym w452.S0.mem 0 136 8 == .bin .shr .W64 (.load 0 112 8) (.lit 1) &&
    writesWithin w452.S0 [(0, 136, 144), (0, 648, 656)] && w452.S0.regions == [2400]) = true := by
  decide +kernel

theorem w460_ok : (keeps w460.S0 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w460.S0.reg .rax == some (.bin .and .W64 (.bin .add .W64 (.load 1 688 8) (.lit 127)) (.load 0 648 8)) &&
    w460.S0.reg .rbx == some (.reg .rcx) && w460.S0.reg .rcx == some (.load 1 688 8) &&
    w460.S0.reg .rsi == some (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.load 1 688 8) (.lit 127)) (.load 0 648
      8))
      (.load 1 688 8)) && w460.S0.reg .rdi == some (.lit 48) && w460.S0.reg .rsp == some (.ptr 0 24) &&
    w460.S0.reg .r14 == some (.reg .rax) && loadSym w460.S0.mem 0 24 8 == .retAddr &&
    loadSym w460.S0.mem 0 96 8 == .load 1 712 8 && loadSym w460.S0.mem 0 72 8 == .load 1 704 8 &&
    loadSym w460.S0.mem 0 128 8 == .load 1 696 8 && loadSym w460.S0.mem 0 1448 8 == .load 1 680 8 &&
    loadSym w460.S0.mem 0 1440 8 == .load 1 672 8 && loadSym w460.S0.mem 0 1456 8 == .load 1 688 8 &&
    writesWithin w460.S0 [(0, 24, 32), (0, 72, 80), (0, 96, 104), (0, 128, 136), (0, 1440, 1464)] &&
    w460.S0.regions == [2400, 720] && keeps w460.S1 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w460.S1.reg .rax == some (.bin .and .W64 (.bin .add .W64 (.load 1 688 8) (.lit 127)) (.load 0 648 8)) &&
    w460.S1.reg .rbx == some (.reg .rcx) && w460.S1.reg .rcx == some (.load 1 688 8) &&
    w460.S1.reg .rsi == some (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.load 1 688 8) (.lit 127)) (.load 0 648
      8))
      (.load 1 688 8)) && w460.S1.reg .rdi == some (.lit 48) && w460.S1.reg .rsp == some (.ptr 0 24) &&
    w460.S1.reg .r14 == some (.reg .rax) && loadSym w460.S1.mem 0 24 8 == .retAddr &&
    loadSym w460.S1.mem 0 1456 8 == .bin .and .W64 (.bin .add .W64 (.load 1 688 8) (.lit 127)) (.load 0 648 8) &&
    loadSym w460.S1.mem 0 96 8 == .load 1 712 8 && loadSym w460.S1.mem 0 72 8 == .load 1 704 8 &&
    loadSym w460.S1.mem 0 128 8 == .load 1 696 8 && loadSym w460.S1.mem 0 1448 8 == .load 1 680 8 &&
    loadSym w460.S1.mem 0 1440 8 == .load 1 672 8 &&
    writesWithin w460.S1 [(0, 24, 32), (0, 72, 80), (0, 96, 104), (0, 128, 136), (0, 1440, 1464)] &&
    w460.S1.regions == [2400, 720] && keeps w460.S2 [.rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w460.S2.reg .rax == some (.bin .and .W64 (.bin .add .W64 (.load 1 688 8) (.lit 127)) (.load 0 648 8)) &&
    w460.S2.reg .rbx == some (.reg .rcx) && w460.S2.reg .rcx == some (.load 1 688 8) &&
    w460.S2.reg .rdx == some (.lit 1) &&
    w460.S2.reg .rsi == some (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.load 1 688 8) (.lit 127)) (.load 0 648
      8))
      (.load 1 688 8)) && w460.S2.reg .rdi == some (.ptr 0 1440) && w460.S2.reg .rsp == some (.ptr 0 24) &&
    w460.S2.reg .r14 == some (.reg .rax) && loadSym w460.S2.mem 0 24 8 == .retAddr &&
    loadSym w460.S2.mem 0 96 8 == .load 1 712 8 && loadSym w460.S2.mem 0 72 8 == .load 1 704 8 &&
    loadSym w460.S2.mem 0 128 8 == .load 1 696 8 && loadSym w460.S2.mem 0 1448 8 == .load 1 680 8 &&
    loadSym w460.S2.mem 0 1440 8 == .load 1 672 8 && loadSym w460.S2.mem 0 1456 8 == .load 1 688 8 &&
    writesWithin w460.S2 [(0, 24, 32), (0, 72, 80), (0, 96, 104), (0, 128, 136), (0, 1440, 1464)] &&
    w460.S2.regions == [2400, 720]) = true := by
  decide +kernel

theorem w482_ok : (csOk w482.S0 && keeps w482.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w482.S0.reg .rdi == some (.lit 48) && w482.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w482.S0.mem 0 24 8 == .retAddr && writesWithin w482.S0 [(0, 24, 32)] &&
    w482.S0.regions == [2400]) = true := by
  decide +kernel

theorem w490_ok : (csOk w490.S0 && keeps w490.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w490.S0.reg .rsp == some (.ptr 0 32) && w490.S0.mem == [] && w490.S0.regions == [2400] &&
    keeps w490.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w490.S1.reg .rax == some (.load 0 1456 8) && w490.S1.reg .rcx == some (.lit 4) &&
    w490.S1.reg .rdx == some (.load 0 96 8) && w490.S1.reg .rsi == some (.load 0 72 8) &&
    w490.S1.reg .rdi == some (.ptr 0 216) && w490.S1.reg .rsp == some (.ptr 0 24) &&
    w490.S1.reg .r13 == some (.reg .rax) && loadSym w490.S1.mem 0 24 8 == .retAddr &&
    loadSym w490.S1.mem 0 200 8 == .load 0 1448 8 && loadSym w490.S1.mem 0 192 8 == .load 0 1440 8 &&
    loadSym w490.S1.mem 0 208 8 == .load 0 1456 8 && loadSym w490.S1.mem 0 120 8 == .reg .rbx &&
    loadSym w490.S1.mem 0 160 8 == .reg .r14 && loadSym w490.S1.mem 0 168 8 == .reg .r15 &&
    writesWithin w490.S1 [(0, 24, 32), (0, 120, 128), (0, 160, 176), (0, 192, 216)] &&
    w490.S1.regions == [2400]) = true := by
  decide +kernel

theorem w505_ok : (keeps w505.S0 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w505.S0.reg .rax == some (.bin .add .W64 (.load 0 160 8) (.lit 48)) &&
    w505.S0.reg .rcx == some (.bin .add .W64 (.load 0 120 8) (.lit 48)) && w505.S0.reg .rdx == some (.lit 1) &&
    w505.S0.reg .rsi == some (.load 0 160 8) && w505.S0.reg .rsp == some (.ptr 0 32) &&
    w505.S0.reg .r14 == some (.load 0 120 8) && w505.S0.reg .r15 == some (.bin .add .W64 (.load 0 168 8) (.lit 1)) &&
    loadSym w505.S0.mem 2 416 8 == .lit 1 && loadSym w505.S0.mem 2 408 8 == .reg .r13 &&
    loadSym w505.S0.mem 2 400 8 == .lit 1 && loadSym w505.S0.mem 0 200 8 == .reg .r13 &&
    loadSym w505.S0.mem 0 192 8 == .lit 1 && loadSym w505.S0.mem 0 208 8 == .lit 1 &&
    loadSym w505.S0.mem 0 1264 8 == .lit 1 && loadSym w505.S0.mem 0 1256 8 == .reg .r13 &&
    loadSym w505.S0.mem 0 1248 8 == .lit 1 && loadSym w505.S0.mem 1 24 8 == .load 0 216 8 &&
    loadSym w505.S0.mem 1 16 8 == .load 0 208 8 && loadSym w505.S0.mem 1 8 8 == .load 0 200 8 &&
    loadSym w505.S0.mem 1 0 8 == .load 0 192 8 && loadSym w505.S0.mem 1 40 8 == .load 0 232 8 &&
    loadSym w505.S0.mem 1 32 8 == .load 0 224 8 &&
    writesWithin w505.S0 [(0, 192, 216), (0, 1248, 1272), (1, 0, 48), (2, 400, 424)] &&
    w505.S0.regions == [2400, 48, 424] && keeps w505.S1 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w505.S1.reg .rax == some (.ptr 0 1760) && w505.S1.reg .rcx == some (.lit 0) &&
    w505.S1.reg .rdx == some (.lit 1) && w505.S1.reg .rsi == some (.load 0 160 8) &&
    w505.S1.reg .rsp == some (.ptr 0 32) && w505.S1.reg .r14 == some (.load 0 120 8) &&
    w505.S1.reg .r15 == some (.bin .add .W64 (.load 0 168 8) (.lit 1)) && loadSym w505.S1.mem 0 720 8 == .lit 0 &&
    loadSym w505.S1.mem 0 712 8 == .lit 0 && loadSym w505.S1.mem 0 704 8 == .lit 0 &&
    loadSym w505.S1.mem 0 1784 8 == .load 0 456 8 && loadSym w505.S1.mem 0 1776 8 == .load 0 448 8 &&
    loadSym w505.S1.mem 0 1768 8 == .load 0 440 8 && loadSym w505.S1.mem 0 1760 8 == .load 0 432 8 &&
    loadSym w505.S1.mem 0 1816 8 == .load 0 488 8 && loadSym w505.S1.mem 0 1808 8 == .load 0 480 8 &&
    loadSym w505.S1.mem 0 1800 8 == .load 0 472 8 && loadSym w505.S1.mem 0 1792 8 == .load 0 464 8 &&
    loadSym w505.S1.mem 0 1824 8 == .load 0 496 8 && loadSym w505.S1.mem 2 416 8 == .lit 1 &&
    loadSym w505.S1.mem 2 408 8 == .reg .r13 && loadSym w505.S1.mem 2 400 8 == .lit 1 &&
    loadSym w505.S1.mem 0 200 8 == .reg .r13 && loadSym w505.S1.mem 0 192 8 == .lit 1 &&
    loadSym w505.S1.mem 0 208 8 == .lit 1 && loadSym w505.S1.mem 0 1264 8 == .lit 1 &&
    loadSym w505.S1.mem 0 1256 8 == .reg .r13 && loadSym w505.S1.mem 0 1248 8 == .lit 1 &&
    loadSym w505.S1.mem 1 24 8 == .load 0 216 8 && loadSym w505.S1.mem 1 16 8 == .load 0 208 8 &&
    loadSym w505.S1.mem 1 8 8 == .load 0 200 8 && loadSym w505.S1.mem 1 0 8 == .load 0 192 8 &&
    loadSym w505.S1.mem 1 40 8 == .load 0 232 8 && loadSym w505.S1.mem 1 32 8 == .load 0 224 8 &&
writesWithin w505.S1 [(0, 192, 216), (0, 704, 728), (0, 1248, 1272), (0, 1760, 1832), (1, 0, 48), (2, 400, 424)] &&
    w505.S1.regions == [2400, 48, 424] && keeps w505.S2 [.rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w505.S2.reg .rax == some (.lit 12297829382473034411) &&
    w505.S2.reg .rbx == some (.bin .shr .W64 (.bin .mulhi .W64 (.lit 12297829382473034411) (.bin .sub .W64 (.lit 96)
      (.load 0 160 8))) (.lit 5)) && w505.S2.reg .rcx == some (.load 0 496 8) &&
    w505.S2.reg .rdx == some (.bin .sub .W64 (.lit 96) (.load 0 160 8)) &&
    w505.S2.reg .rsi == some (.load 0 160 8) && w505.S2.reg .rsp == some (.ptr 0 32) &&
    w505.S2.reg .r14 == some (.load 0 120 8) && w505.S2.reg .r15 == some (.bin .add .W64 (.load 0 168 8) (.lit 1)) &&
    loadSym w505.S2.mem 0 1784 8 == .load 0 456 8 && loadSym w505.S2.mem 0 1776 8 == .load 0 448 8 &&
    loadSym w505.S2.mem 0 1768 8 == .load 0 440 8 && loadSym w505.S2.mem 0 1760 8 == .load 0 432 8 &&
    loadSym w505.S2.mem 0 1816 8 == .load 0 488 8 && loadSym w505.S2.mem 0 1808 8 == .load 0 480 8 &&
    loadSym w505.S2.mem 0 1800 8 == .load 0 472 8 && loadSym w505.S2.mem 0 1792 8 == .load 0 464 8 &&
    loadSym w505.S2.mem 0 1824 8 == .load 0 496 8 && loadSym w505.S2.mem 2 416 8 == .lit 1 &&
    loadSym w505.S2.mem 2 408 8 == .reg .r13 && loadSym w505.S2.mem 2 400 8 == .lit 1 &&
    loadSym w505.S2.mem 0 200 8 == .reg .r13 && loadSym w505.S2.mem 0 192 8 == .lit 1 &&
    loadSym w505.S2.mem 0 208 8 == .lit 1 && loadSym w505.S2.mem 0 1264 8 == .lit 1 &&
    loadSym w505.S2.mem 0 1256 8 == .reg .r13 && loadSym w505.S2.mem 0 1248 8 == .lit 1 &&
    loadSym w505.S2.mem 1 24 8 == .load 0 216 8 && loadSym w505.S2.mem 1 16 8 == .load 0 208 8 &&
    loadSym w505.S2.mem 1 8 8 == .load 0 200 8 && loadSym w505.S2.mem 1 0 8 == .load 0 192 8 &&
    loadSym w505.S2.mem 1 40 8 == .load 0 232 8 && loadSym w505.S2.mem 1 32 8 == .load 0 224 8 &&
    writesWithin w505.S2 [(0, 192, 216), (0, 1248, 1272), (0, 1760, 1832), (1, 0, 48), (2, 400, 424)] &&
    w505.S2.regions == [2400, 48, 424] &&
    keeps w505.S3 [.rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w505.S3.reg .rax == some (.reg .r13) && w505.S3.reg .rdi == some (.load 0 72 8) &&
    w505.S3.reg .rsp == some (.ptr 0 24) && w505.S3.reg .r15 == some (.load 0 168 8) &&
    loadSym w505.S3.mem 0 24 8 == .retAddr && loadSym w505.S3.mem 0 200 8 == .reg .r13 &&
    loadSym w505.S3.mem 0 192 8 == .lit 1 && loadSym w505.S3.mem 0 208 8 == .lit 1 &&
    loadSym w505.S3.mem 0 1264 8 == .lit 1 && loadSym w505.S3.mem 0 1256 8 == .reg .r13 &&
    loadSym w505.S3.mem 0 1248 8 == .lit 1 && loadSym w505.S3.mem 1 24 8 == .load 0 216 8 &&
    loadSym w505.S3.mem 1 16 8 == .load 0 208 8 && loadSym w505.S3.mem 1 8 8 == .load 0 200 8 &&
    loadSym w505.S3.mem 1 0 8 == .load 0 192 8 && loadSym w505.S3.mem 1 40 8 == .load 0 232 8 &&
    loadSym w505.S3.mem 1 32 8 == .load 0 224 8 &&
    writesWithin w505.S3 [(0, 24, 32), (0, 192, 216), (0, 1248, 1272), (1, 0, 48)] &&
    w505.S3.regions == [2400, 48, 424] &&
    keeps w505.S4 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w505.S4.reg .rax == some (.lit 1) && w505.S4.reg .rcx == some (.lit 1) && w505.S4.reg .rsp == some (.ptr 0 32) &&
    w505.S4.reg .r14 == some (.lit 0) && w505.S4.reg .r15 == some (.lit 2) &&
    loadSym w505.S4.mem 0 1264 8 == .lit 1 && loadSym w505.S4.mem 0 1256 8 == .reg .r13 &&
    loadSym w505.S4.mem 0 1248 8 == .lit 1 && loadSym w505.S4.mem 1 24 8 == .load 0 216 8 &&
    loadSym w505.S4.mem 1 16 8 == .load 0 208 8 && loadSym w505.S4.mem 1 8 8 == .load 0 200 8 &&
    loadSym w505.S4.mem 1 0 8 == .load 0 192 8 && loadSym w505.S4.mem 1 40 8 == .load 0 232 8 &&
    loadSym w505.S4.mem 1 32 8 == .load 0 224 8 && writesWithin w505.S4 [(0, 1248, 1272), (1, 0, 48)] &&
    w505.S4.regions == [2400, 48, 424]) = true := by
  decide +kernel

theorem w518_ok : (csOk w518.S0 && keeps w518.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w518.S0.reg .rax == some (.bin .add .W64 (.reg .r14) (.reg .r13)) && w518.S0.reg .rsp == some (.ptr 0 32) &&
    w518.S0.mem == [] && w518.S0.regions == [2400, 48] &&
    keeps w518.S1 [.rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w518.S1.reg .rax == some (.lit 36028797018963952) && w518.S1.reg .rbx == some (.lit 8) &&
    w518.S1.reg .rcx == some (.load 1 8 8) && w518.S1.reg .rdx == some (.ptr 0 192) &&
    w518.S1.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_17.sym)) &&
    w518.S1.reg .rdi == some (.bin .and .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64 (.load 1 16 8)
      (.lit 2))) (.lit 3)) (.lit 36028797018963952)) && w518.S1.reg .rsp == some (.ptr 0 24) &&
    w518.S1.reg .r12 == some (.bin .and .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64 (.load 1 16 8)
      (.lit 2))) (.lit 3)) (.lit 36028797018963952)) && loadSym w518.S1.mem 0 24 8 == .retAddr &&
    loadSym w518.S1.mem 0 224 8 == .lit 8 && loadSym w518.S1.mem 0 216 8 == .load 1 40 8 &&
    loadSym w518.S1.mem 0 208 8 == .load 1 32 8 && loadSym w518.S1.mem 0 200 8 == .load 1 16 8 &&
    loadSym w518.S1.mem 0 192 8 == .load 1 8 8 && loadSym w518.S1.mem 0 40 8 == .lit 0 &&
    loadSym w518.S1.mem 0 56 8 == .reg .rcx &&
    writesWithin w518.S1 [(0, 24, 32), (0, 40, 48), (0, 56, 64), (0, 192, 232)] && w518.S1.regions == [2400, 48] &&
    keeps w518.S2 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r14] && w518.S2.reg .rax == some (.lit 36028797018963952) &&
    w518.S2.reg .rcx == some (.load 1 8 8) && w518.S2.reg .rdx == some (.load 1 16 8) &&
    w518.S2.reg .rsi == some (.lit 8) &&
    w518.S2.reg .rdi == some (.bin .shl .W64 (.bin .and .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64
      (.load 1 16 8) (.lit 2))) (.lit 3)) (.lit 36028797018963952)) (.lit 7)) &&
    w518.S2.reg .rsp == some (.ptr 0 24) &&
    w518.S2.reg .r12 == some (.bin .and .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64 (.load 1 16 8)
      (.lit 2))) (.lit 3)) (.lit 36028797018963952)) && w518.S2.reg .r13 == some (.load 1 8 8) &&
    w518.S2.reg .r15 == some (.reg .r13) && loadSym w518.S2.mem 0 24 8 == .retAddr &&
    loadSym w518.S2.mem 0 144 8 == .reg .r15 && loadSym w518.S2.mem 0 48 8 == .load 1 16 8 &&
    loadSym w518.S2.mem 0 64 8 == .load 1 32 8 && loadSym w518.S2.mem 0 88 8 == .load 1 40 8 &&
    loadSym w518.S2.mem 0 56 8 == .reg .rcx &&
    writesWithin w518.S2 [(0, 24, 32), (0, 48, 72), (0, 88, 96), (0, 144, 152)] &&
    w518.S2.regions == [2400, 48]) = true := by
  decide +kernel

theorem w545_ok : (csOk w545.S0 && keeps w545.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w545.S0.reg .rsp == some (.ptr 0 32) && w545.S0.mem == [] && w545.S0.regions == [2400] &&
    keeps w545.S1 [.rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w545.S1.reg .rax == some (.bin .mul .W64 (.reg .r12) (.lit 8)) && w545.S1.reg .rbx == some (.reg .rax) &&
    w545.S1.reg .rcx == some (.reg .r13) && w545.S1.reg .rdx == some (.ptr 0 192) &&
    w545.S1.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_17.sym)) &&
    w545.S1.reg .rdi == some (.reg .r12) && w545.S1.reg .rsp == some (.ptr 0 24) &&
    w545.S1.reg .r13 == some (.reg .r15) && w545.S1.reg .r15 == some (.load 0 144 8) &&
    loadSym w545.S1.mem 0 24 8 == .retAddr && loadSym w545.S1.mem 0 224 8 == .reg .rax &&
    loadSym w545.S1.mem 0 216 8 == .load 0 88 8 && loadSym w545.S1.mem 0 208 8 == .load 0 64 8 &&
    loadSym w545.S1.mem 0 200 8 == .load 0 48 8 && loadSym w545.S1.mem 0 192 8 == .reg .r13 &&
    loadSym w545.S1.mem 0 40 8 == .bin .mul .W64 (.reg .r12) (.lit 8) &&
    writesWithin w545.S1 [(0, 24, 32), (0, 40, 48), (0, 192, 232)] && w545.S1.regions == [2400]) = true := by
  decide +kernel

theorem w571_ok : (keeps w571.S0 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w571.S0.reg .rax == some (.bin .merge .W8 (.un .trunc .W32 (.reg .r15)) (.bin .and .W8 (.un .trunc .W32 (.reg .r15))
      (.lit 62))) &&
    w571.S0.reg .rcx == some (.bin .shl .W64 (.lit 4) (.bin .merge .W8 (.un .trunc .W32 (.reg .r15)) (.bin .and .W8 (.un
      .trunc .W32 (.reg .r15)) (.lit 62)))) && w571.S0.reg .rdx == some (.load 0 96 8) &&
    w571.S0.reg .rsi == some (.load 0 72 8) && w571.S0.reg .rdi == some (.ptr 0 216) &&
    w571.S0.reg .rsp == some (.ptr 0 24) && w571.S0.reg .r12 == some (.bin .shl .W64 (.reg .r12) (.lit 3)) &&
    loadSym w571.S0.mem 0 24 8 == .retAddr && loadSym w571.S0.mem 0 208 8 == .bin .shl .W64 (.reg .r12) (.lit 3) &&
    loadSym w571.S0.mem 0 200 8 == .reg .rbx && loadSym w571.S0.mem 0 192 8 == .load 0 40 8 &&
    writesWithin w571.S0 [(0, 24, 32), (0, 192, 216)] && w571.S0.regions == [2400]) = true := by
  decide +kernel

theorem w584_ok : (keeps w584.S0 [.rax, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w584.S0.reg .rbx == some (.load 0 56 8) && w584.S0.reg .rcx == some (.bin .add .W64 (.load 0 56 8) (.lit 1)) &&
    w584.S0.reg .rsp == some (.ptr 0 32) && w584.S0.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) &&
    w584.S0.reg .r15 == some (.bin .add .W64 (.lit 2) (.reg .r15)) &&
    loadSym w584.S0.mem 0 1264 8 == .bin .add .W64 (.load 0 56 8) (.lit 1) &&
    loadSym w584.S0.mem 1 72 8 == .load 0 216 8 && loadSym w584.S0.mem 1 64 8 == .load 0 208 8 &&
    loadSym w584.S0.mem 1 56 8 == .load 0 200 8 && loadSym w584.S0.mem 1 48 8 == .load 0 192 8 &&
    loadSym w584.S0.mem 1 88 8 == .load 0 232 8 && loadSym w584.S0.mem 1 80 8 == .load 0 224 8 &&
    writesWithin w584.S0 [(0, 1264, 1272), (1, 48, 96)] && w584.S0.regions == [2400, 96, 424] &&
    keeps w584.S1 [.rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w584.S1.reg .rax == some (.bin .add .W64 (.load 0 160 8) (.lit 48)) && w584.S1.reg .rbx == some (.load 0 56 8) &&
    w584.S1.reg .rcx == some (.bin .add .W64 (.load 0 120 8) (.lit 48)) &&
    w584.S1.reg .rdx == some (.bin .add .W64 (.load 0 56 8) (.lit 1)) && w584.S1.reg .rsi == some (.load 0 160 8) &&
    w584.S1.reg .rsp == some (.ptr 0 32) && w584.S1.reg .r14 == some (.load 0 120 8) &&
    w584.S1.reg .r15 == some (.bin .add .W64 (.load 0 168 8) (.lit 1)) &&
    loadSym w584.S1.mem 2 416 8 == .bin .add .W64 (.load 0 56 8) (.lit 1) &&
    loadSym w584.S1.mem 2 408 8 == .load 0 1256 8 && loadSym w584.S1.mem 2 400 8 == .load 0 1248 8 &&
    loadSym w584.S1.mem 0 200 8 == .load 0 1256 8 && loadSym w584.S1.mem 0 192 8 == .load 0 1248 8 &&
    loadSym w584.S1.mem 0 208 8 == .bin .add .W64 (.load 0 56 8) (.lit 1) &&
    loadSym w584.S1.mem 0 1264 8 == .bin .add .W64 (.load 0 56 8) (.lit 1) &&
    loadSym w584.S1.mem 1 72 8 == .load 0 216 8 && loadSym w584.S1.mem 1 64 8 == .load 0 208 8 &&
    loadSym w584.S1.mem 1 56 8 == .load 0 200 8 && loadSym w584.S1.mem 1 48 8 == .load 0 192 8 &&
    loadSym w584.S1.mem 1 88 8 == .load 0 232 8 && loadSym w584.S1.mem 1 80 8 == .load 0 224 8 &&
    writesWithin w584.S1 [(0, 192, 216), (0, 1264, 1272), (1, 48, 96), (2, 400, 424)] &&
    w584.S1.regions == [2400, 96, 424] && keeps w584.S2 [.rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w584.S2.reg .rax == some (.ptr 0 1760) && w584.S2.reg .rbx == some (.load 0 56 8) &&
    w584.S2.reg .rcx == some (.lit 0) && w584.S2.reg .rdx == some (.bin .add .W64 (.load 0 56 8) (.lit 1)) &&
    w584.S2.reg .rsi == some (.load 0 160 8) && w584.S2.reg .rsp == some (.ptr 0 32) &&
    w584.S2.reg .r14 == some (.load 0 120 8) && w584.S2.reg .r15 == some (.bin .add .W64 (.load 0 168 8) (.lit 1)) &&
    loadSym w584.S2.mem 0 720 8 == .lit 0 && loadSym w584.S2.mem 0 712 8 == .lit 0 &&
    loadSym w584.S2.mem 0 704 8 == .lit 0 && loadSym w584.S2.mem 0 1784 8 == .load 0 456 8 &&
    loadSym w584.S2.mem 0 1776 8 == .load 0 448 8 && loadSym w584.S2.mem 0 1768 8 == .load 0 440 8 &&
    loadSym w584.S2.mem 0 1760 8 == .load 0 432 8 && loadSym w584.S2.mem 0 1816 8 == .load 0 488 8 &&
    loadSym w584.S2.mem 0 1808 8 == .load 0 480 8 && loadSym w584.S2.mem 0 1800 8 == .load 0 472 8 &&
    loadSym w584.S2.mem 0 1792 8 == .load 0 464 8 && loadSym w584.S2.mem 0 1824 8 == .load 0 496 8 &&
    loadSym w584.S2.mem 2 416 8 == .bin .add .W64 (.load 0 56 8) (.lit 1) &&
    loadSym w584.S2.mem 2 408 8 == .load 0 1256 8 && loadSym w584.S2.mem 2 400 8 == .load 0 1248 8 &&
    loadSym w584.S2.mem 0 200 8 == .load 0 1256 8 && loadSym w584.S2.mem 0 192 8 == .load 0 1248 8 &&
    loadSym w584.S2.mem 0 208 8 == .bin .add .W64 (.load 0 56 8) (.lit 1) &&
    loadSym w584.S2.mem 0 1264 8 == .bin .add .W64 (.load 0 56 8) (.lit 1) &&
    loadSym w584.S2.mem 1 72 8 == .load 0 216 8 && loadSym w584.S2.mem 1 64 8 == .load 0 208 8 &&
    loadSym w584.S2.mem 1 56 8 == .load 0 200 8 && loadSym w584.S2.mem 1 48 8 == .load 0 192 8 &&
    loadSym w584.S2.mem 1 88 8 == .load 0 232 8 && loadSym w584.S2.mem 1 80 8 == .load 0 224 8 &&
writesWithin w584.S2 [(0, 192, 216), (0, 704, 728), (0, 1264, 1272), (0, 1760, 1832), (1, 48, 96), (2, 400, 424)] &&
    w584.S2.regions == [2400, 96, 424] && keeps w584.S3 [.rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w584.S3.reg .rax == some (.lit 12297829382473034411) &&
    w584.S3.reg .rbx == some (.bin .shr .W64 (.bin .mulhi .W64 (.lit 12297829382473034411) (.bin .sub .W64 (.lit 96)
      (.load 0 160 8))) (.lit 5)) && w584.S3.reg .rcx == some (.load 0 496 8) &&
    w584.S3.reg .rdx == some (.bin .sub .W64 (.lit 96) (.load 0 160 8)) &&
    w584.S3.reg .rsi == some (.load 0 160 8) && w584.S3.reg .rsp == some (.ptr 0 32) &&
    w584.S3.reg .r14 == some (.load 0 120 8) && w584.S3.reg .r15 == some (.bin .add .W64 (.load 0 168 8) (.lit 1)) &&
    loadSym w584.S3.mem 0 1784 8 == .load 0 456 8 && loadSym w584.S3.mem 0 1776 8 == .load 0 448 8 &&
    loadSym w584.S3.mem 0 1768 8 == .load 0 440 8 && loadSym w584.S3.mem 0 1760 8 == .load 0 432 8 &&
    loadSym w584.S3.mem 0 1816 8 == .load 0 488 8 && loadSym w584.S3.mem 0 1808 8 == .load 0 480 8 &&
    loadSym w584.S3.mem 0 1800 8 == .load 0 472 8 && loadSym w584.S3.mem 0 1792 8 == .load 0 464 8 &&
    loadSym w584.S3.mem 0 1824 8 == .load 0 496 8 &&
    loadSym w584.S3.mem 2 416 8 == .bin .add .W64 (.load 0 56 8) (.lit 1) &&
    loadSym w584.S3.mem 2 408 8 == .load 0 1256 8 && loadSym w584.S3.mem 2 400 8 == .load 0 1248 8 &&
    loadSym w584.S3.mem 0 200 8 == .load 0 1256 8 && loadSym w584.S3.mem 0 192 8 == .load 0 1248 8 &&
    loadSym w584.S3.mem 0 208 8 == .bin .add .W64 (.load 0 56 8) (.lit 1) &&
    loadSym w584.S3.mem 0 1264 8 == .bin .add .W64 (.load 0 56 8) (.lit 1) &&
    loadSym w584.S3.mem 1 72 8 == .load 0 216 8 && loadSym w584.S3.mem 1 64 8 == .load 0 208 8 &&
    loadSym w584.S3.mem 1 56 8 == .load 0 200 8 && loadSym w584.S3.mem 1 48 8 == .load 0 192 8 &&
    loadSym w584.S3.mem 1 88 8 == .load 0 232 8 && loadSym w584.S3.mem 1 80 8 == .load 0 224 8 &&
    writesWithin w584.S3 [(0, 192, 216), (0, 1264, 1272), (0, 1760, 1832), (1, 48, 96), (2, 400, 424)] &&
    w584.S3.regions == [2400, 96, 424] && keeps w584.S4 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w584.S4.reg .rax == some (.load 0 1256 8) && w584.S4.reg .rbx == some (.load 0 56 8) &&
    w584.S4.reg .rcx == some (.bin .add .W64 (.load 0 56 8) (.lit 1)) && w584.S4.reg .rdi == some (.load 0 72 8) &&
    w584.S4.reg .rsp == some (.ptr 0 24) && w584.S4.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) &&
    w584.S4.reg .r15 == some (.load 0 168 8) && loadSym w584.S4.mem 0 24 8 == .retAddr &&
    loadSym w584.S4.mem 0 200 8 == .load 0 1256 8 && loadSym w584.S4.mem 0 192 8 == .load 0 1248 8 &&
    loadSym w584.S4.mem 0 208 8 == .bin .add .W64 (.load 0 56 8) (.lit 1) &&
    loadSym w584.S4.mem 0 1264 8 == .bin .add .W64 (.load 0 56 8) (.lit 1) &&
    loadSym w584.S4.mem 1 72 8 == .load 0 216 8 && loadSym w584.S4.mem 1 64 8 == .load 0 208 8 &&
    loadSym w584.S4.mem 1 56 8 == .load 0 200 8 && loadSym w584.S4.mem 1 48 8 == .load 0 192 8 &&
    loadSym w584.S4.mem 1 88 8 == .load 0 232 8 && loadSym w584.S4.mem 1 80 8 == .load 0 224 8 &&
    writesWithin w584.S4 [(0, 24, 32), (0, 192, 216), (0, 1264, 1272), (1, 48, 96)] &&
    w584.S4.regions == [2400, 96, 424] &&
    keeps w584.S5 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w584.S5.reg .rbx == some (.load 0 56 8) && w584.S5.reg .rdi == some (.ptr 0 1248) &&
    w584.S5.reg .rsp == some (.ptr 0 24) && loadSym w584.S5.mem 0 24 8 == .retAddr &&
    writesWithin w584.S5 [(0, 24, 32)] && w584.S5.regions == [2400, 96, 424]) = true := by
  decide +kernel

theorem w589_ok : (keeps w589.S0 [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w589.S0.reg .rcx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) && w589.S0.reg .rsp == some (.ptr 0 32) &&
    w589.S0.reg .r13 == some (.load 0 1256 8) && w589.S0.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) &&
    w589.S0.reg .r15 == some (.bin .add .W64 (.lit 2) (.reg .r15)) &&
    loadSym w589.S0.mem 0 1264 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w589.S0.mem 1 72 8 == .load 0 216 8 && loadSym w589.S0.mem 1 64 8 == .load 0 208 8 &&
    loadSym w589.S0.mem 1 56 8 == .load 0 200 8 && loadSym w589.S0.mem 1 48 8 == .load 0 192 8 &&
    loadSym w589.S0.mem 1 88 8 == .load 0 232 8 && loadSym w589.S0.mem 1 80 8 == .load 0 224 8 &&
    writesWithin w589.S0 [(0, 1264, 1272), (1, 48, 96)] && w589.S0.regions == [2400, 96, 424] &&
    keeps w589.S1 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w589.S1.reg .rax == some (.bin .add .W64 (.load 0 160 8) (.lit 48)) &&
    w589.S1.reg .rcx == some (.bin .add .W64 (.load 0 120 8) (.lit 48)) &&
    w589.S1.reg .rdx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) && w589.S1.reg .rsi == some (.load 0 160 8) &&
    w589.S1.reg .rsp == some (.ptr 0 32) && w589.S1.reg .r13 == some (.load 0 1256 8) &&
    w589.S1.reg .r14 == some (.load 0 120 8) && w589.S1.reg .r15 == some (.bin .add .W64 (.load 0 168 8) (.lit 1)) &&
    loadSym w589.S1.mem 2 416 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w589.S1.mem 2 408 8 == .load 0 1256 8 && loadSym w589.S1.mem 2 400 8 == .load 0 1248 8 &&
    loadSym w589.S1.mem 0 200 8 == .load 0 1256 8 && loadSym w589.S1.mem 0 192 8 == .load 0 1248 8 &&
    loadSym w589.S1.mem 0 208 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w589.S1.mem 0 1264 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w589.S1.mem 1 72 8 == .load 0 216 8 && loadSym w589.S1.mem 1 64 8 == .load 0 208 8 &&
    loadSym w589.S1.mem 1 56 8 == .load 0 200 8 && loadSym w589.S1.mem 1 48 8 == .load 0 192 8 &&
    loadSym w589.S1.mem 1 88 8 == .load 0 232 8 && loadSym w589.S1.mem 1 80 8 == .load 0 224 8 &&
    writesWithin w589.S1 [(0, 192, 216), (0, 1264, 1272), (1, 48, 96), (2, 400, 424)] &&
    w589.S1.regions == [2400, 96, 424] && keeps w589.S2 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w589.S2.reg .rax == some (.ptr 0 1760) && w589.S2.reg .rcx == some (.lit 0) &&
    w589.S2.reg .rdx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) && w589.S2.reg .rsi == some (.load 0 160 8) &&
    w589.S2.reg .rsp == some (.ptr 0 32) && w589.S2.reg .r13 == some (.load 0 1256 8) &&
    w589.S2.reg .r14 == some (.load 0 120 8) && w589.S2.reg .r15 == some (.bin .add .W64 (.load 0 168 8) (.lit 1)) &&
    loadSym w589.S2.mem 0 720 8 == .lit 0 && loadSym w589.S2.mem 0 712 8 == .lit 0 &&
    loadSym w589.S2.mem 0 704 8 == .lit 0 && loadSym w589.S2.mem 0 1784 8 == .load 0 456 8 &&
    loadSym w589.S2.mem 0 1776 8 == .load 0 448 8 && loadSym w589.S2.mem 0 1768 8 == .load 0 440 8 &&
    loadSym w589.S2.mem 0 1760 8 == .load 0 432 8 && loadSym w589.S2.mem 0 1816 8 == .load 0 488 8 &&
    loadSym w589.S2.mem 0 1808 8 == .load 0 480 8 && loadSym w589.S2.mem 0 1800 8 == .load 0 472 8 &&
    loadSym w589.S2.mem 0 1792 8 == .load 0 464 8 && loadSym w589.S2.mem 0 1824 8 == .load 0 496 8 &&
    loadSym w589.S2.mem 2 416 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w589.S2.mem 2 408 8 == .load 0 1256 8 && loadSym w589.S2.mem 2 400 8 == .load 0 1248 8 &&
    loadSym w589.S2.mem 0 200 8 == .load 0 1256 8 && loadSym w589.S2.mem 0 192 8 == .load 0 1248 8 &&
    loadSym w589.S2.mem 0 208 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w589.S2.mem 0 1264 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w589.S2.mem 1 72 8 == .load 0 216 8 && loadSym w589.S2.mem 1 64 8 == .load 0 208 8 &&
    loadSym w589.S2.mem 1 56 8 == .load 0 200 8 && loadSym w589.S2.mem 1 48 8 == .load 0 192 8 &&
    loadSym w589.S2.mem 1 88 8 == .load 0 232 8 && loadSym w589.S2.mem 1 80 8 == .load 0 224 8 &&
writesWithin w589.S2 [(0, 192, 216), (0, 704, 728), (0, 1264, 1272), (0, 1760, 1832), (1, 48, 96), (2, 400, 424)] &&
    w589.S2.regions == [2400, 96, 424] && keeps w589.S3 [.rdi, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w589.S3.reg .rax == some (.lit 12297829382473034411) &&
    w589.S3.reg .rbx == some (.bin .shr .W64 (.bin .mulhi .W64 (.lit 12297829382473034411) (.bin .sub .W64 (.lit 96)
      (.load 0 160 8))) (.lit 5)) && w589.S3.reg .rcx == some (.load 0 496 8) &&
    w589.S3.reg .rdx == some (.bin .sub .W64 (.lit 96) (.load 0 160 8)) &&
    w589.S3.reg .rsi == some (.load 0 160 8) && w589.S3.reg .rsp == some (.ptr 0 32) &&
    w589.S3.reg .r13 == some (.load 0 1256 8) && w589.S3.reg .r14 == some (.load 0 120 8) &&
    w589.S3.reg .r15 == some (.bin .add .W64 (.load 0 168 8) (.lit 1)) &&
    loadSym w589.S3.mem 0 1784 8 == .load 0 456 8 && loadSym w589.S3.mem 0 1776 8 == .load 0 448 8 &&
    loadSym w589.S3.mem 0 1768 8 == .load 0 440 8 && loadSym w589.S3.mem 0 1760 8 == .load 0 432 8 &&
    loadSym w589.S3.mem 0 1816 8 == .load 0 488 8 && loadSym w589.S3.mem 0 1808 8 == .load 0 480 8 &&
    loadSym w589.S3.mem 0 1800 8 == .load 0 472 8 && loadSym w589.S3.mem 0 1792 8 == .load 0 464 8 &&
    loadSym w589.S3.mem 0 1824 8 == .load 0 496 8 &&
    loadSym w589.S3.mem 2 416 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w589.S3.mem 2 408 8 == .load 0 1256 8 && loadSym w589.S3.mem 2 400 8 == .load 0 1248 8 &&
    loadSym w589.S3.mem 0 200 8 == .load 0 1256 8 && loadSym w589.S3.mem 0 192 8 == .load 0 1248 8 &&
    loadSym w589.S3.mem 0 208 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w589.S3.mem 0 1264 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w589.S3.mem 1 72 8 == .load 0 216 8 && loadSym w589.S3.mem 1 64 8 == .load 0 208 8 &&
    loadSym w589.S3.mem 1 56 8 == .load 0 200 8 && loadSym w589.S3.mem 1 48 8 == .load 0 192 8 &&
    loadSym w589.S3.mem 1 88 8 == .load 0 232 8 && loadSym w589.S3.mem 1 80 8 == .load 0 224 8 &&
    writesWithin w589.S3 [(0, 192, 216), (0, 1264, 1272), (0, 1760, 1832), (1, 48, 96), (2, 400, 424)] &&
    w589.S3.regions == [2400, 96, 424] && keeps w589.S4 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w589.S4.reg .rax == some (.load 0 1256 8) && w589.S4.reg .rcx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w589.S4.reg .rdi == some (.load 0 72 8) && w589.S4.reg .rsp == some (.ptr 0 24) &&
    w589.S4.reg .r13 == some (.load 0 1256 8) && w589.S4.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) &&
    w589.S4.reg .r15 == some (.load 0 168 8) && loadSym w589.S4.mem 0 24 8 == .retAddr &&
    loadSym w589.S4.mem 0 200 8 == .load 0 1256 8 && loadSym w589.S4.mem 0 192 8 == .load 0 1248 8 &&
    loadSym w589.S4.mem 0 208 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w589.S4.mem 0 1264 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w589.S4.mem 1 72 8 == .load 0 216 8 && loadSym w589.S4.mem 1 64 8 == .load 0 208 8 &&
    loadSym w589.S4.mem 1 56 8 == .load 0 200 8 && loadSym w589.S4.mem 1 48 8 == .load 0 192 8 &&
    loadSym w589.S4.mem 1 88 8 == .load 0 232 8 && loadSym w589.S4.mem 1 80 8 == .load 0 224 8 &&
    writesWithin w589.S4 [(0, 24, 32), (0, 192, 216), (0, 1264, 1272), (1, 48, 96)] &&
    w589.S4.regions == [2400, 96, 424]) = true := by
  decide +kernel

end

end X86.Pilot.LeafBalanceW3
