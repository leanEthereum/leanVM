module

public import X86.Spec.Kit
public import X86.Code.F.Leaf_prove_balance
public meta import X86.Code.F.Leaf_prove_balance
public meta import X86.Sym

/-!
# `prove_balance`: walks `w614`, `w640`, `w644`, `w653`, `w665`, `w689`, `w701`, `w708`, `w727`, `w765`, `w769`,
`w779`

Walk `wI` starts at directive `I` of `Leaf_prove_balance`; the cuts are the loop heads, the frame's restores
and a join (`scripts/walkgen.py`). Region 0 is the frame (aligned to 32 bytes, its base 32 below RSP), or the
pushes and the return address in the entry and exit walks; further regions are the aliases each walk needs.
Each `wI_ok` decides the walk's leaves: registers, writes, regions.
-/

namespace X86.Pilot.LeafBalanceW4

open X86.Sym X86.Code.F.Leaf_prove_balance

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w614` from directive 614, `.LLeaf_prove_balance_69:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin
.mul .W64 (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r15) (.lit 2))) (.lit 8))`. -/
def S614 : SState := ((init [2400, 424] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.ptr 0 32)
    (.bin .mul .W64 (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r15) (.lit 2))) (.lit 8))) 1 0
/-- Walk `w640` from directive 640, `.LLeaf_prove_balance_72:`. -/
def S640 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w644` from directive 644, `addq $48, %r14`. -/
def S644 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w653` from directive 653, `.LLeaf_prove_balance_74:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin
.mul .W64 (.reg .rcx) (.lit 8))`. -/
def S653 : SState := ((init [2400, 680] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.ptr 0 32)
    (.bin .mul .W64 (.reg .rcx) (.lit 8))) 1 0
/-- Walk `w665` from directive 665, `.LLeaf_prove_balance_76:`; regions 1 at `.reg .rbx`, 2 at `.load 1 0 8`, 3 at
`.bin .add .W64 (.load 2 8 8) (.bin .shl .W64 (.bin .add .W64 (.bin .add .W64 (.load 2 16 8) (.lit
18446744073709551615)) (.bin .mul .W64 (.bin .add .W64 (.load 2 16 8) (.lit 18446744073709551615)) (.lit 2)))
(.lit 4))`, 4 at `.bin .add .W64 (.bin .shl .W64 (.bin .add .W64 (.bin .add .W64 (.load 2 16 8) (.lit
18446744073709551615)) (.bin .mul .W64 (.bin .add .W64 (.load 2 16 8) (.lit 18446744073709551615)) (.lit 2)))
(.lit 4)) (.load 2 8 8)`, 5 at `.bin .add .W64 (.ptr 0 32) (.bin .shl .W64 (.reg .r13) (.lit 4))`. -/
def S665 : SState := ((((((init [2400, 8, 24, 8, 48, 688] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rbx) 1
    0).withAlias (.load 1 0 8) 2 0).withAlias (.bin .add .W64 (.load 2 8 8) (.bin .shl .W64 (.bin .add .W64 (.bin .add
    .W64 (.load 2 16 8) (.lit 18446744073709551615)) (.bin .mul .W64 (.bin .add .W64 (.load 2 16 8) (.lit
    18446744073709551615)) (.lit 2))) (.lit 4))) 3 0).withAlias (.bin .add .W64 (.bin .shl .W64 (.bin .add .W64 (.bin
    .add .W64 (.load 2 16 8) (.lit 18446744073709551615)) (.bin .mul .W64 (.bin .add .W64 (.load 2 16 8) (.lit
    18446744073709551615)) (.lit 2))) (.lit 4)) (.load 2 8 8)) 4 0).withAlias (.bin .add .W64 (.ptr 0 32) (.bin .shl
    .W64 (.reg .r13) (.lit 4))) 5 0
/-- Walk `w689` from directive 689, `movq 24(%rsp), %rax`; regions 1 at `.reg .r14`, 2 at `.bin .add .W64 (.ptr 0
32) (.bin .shl .W64 (.reg .r13) (.lit 4))`, 3 at `.load 0 88 8`. -/
def S689 : SState := ((((init [2400, 48, 688, 24] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r14) 1
    0).withAlias (.bin .add .W64 (.ptr 0 32) (.bin .shl .W64 (.reg .r13) (.lit 4))) 2 0).withAlias (.load 0 88 8) 3 0
/-- Walk `w701` from directive 701, `.LLeaf_prove_balance_83:`; regions 1 at `.reg .rbx` -8. -/
def S701 : SState := ((init [2400, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rbx) 1 8
/-- Walk `w708` from directive 708, `movq %rax, %r15`; regions 1 at `.reg .r14`, 2 at `.bin .add .W64 (.ptr 0 32)
(.bin .shl .W64 (.load 0 144 8) (.lit 4))`, 3 at `.load 0 88 8`. -/
def S708 : SState := ((((init [2400, 48, 688, 24] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r14) 1
    0).withAlias (.bin .add .W64 (.ptr 0 32) (.bin .shl .W64 (.load 0 144 8) (.lit 4))) 2 0).withAlias (.load 0 88 8)
    3 0
/-- Walk `w727` from directive 727, `jmp .LLeaf_prove_balance_88`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin
.shl .W64 (.reg .r13) (.lit 4))`. -/
def S727 : SState := ((init [2400, 688] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.bin .add .W64 (.ptr 0 32)
    (.bin .shl .W64 (.reg .r13) (.lit 4))) 1 0
/-- Walk `w765` from directive 765, `movq %r15, %rdi`. -/
def S765 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w769` from directive 769, `cmpq $0, 1744(%rsp)`. -/
def S769 : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Walk `w779` from directive 779, `.LLeaf_prove_balance_102:`. -/
def S779 : SState := (init [2400] [(.rsi, .ptr 0 704), (.rsp, .ptr 0 32)]).withAlign 0 5

sym_walk w614 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 614 S614
sym_walk w640 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 640 S640
sym_walk w644 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 644 S644
sym_walk w653 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 653 S653
sym_walk w665 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 665 S665
sym_walk w689 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 689 S689
sym_walk w701 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 701 S701
sym_walk w708 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 708 S708
sym_walk w727 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 727 S727
sym_walk w765 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 765 S765
sym_walk w769 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 769 S769
sym_walk w779 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352, 1385,
    1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 779 S779

theorem w614_ok : (keeps w614.S0 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w614.S0.reg .rax == some (.bin .add .W64 (.load 0 160 8) (.lit 48)) &&
    w614.S0.reg .rcx == some (.bin .add .W64 (.load 0 120 8) (.lit 48)) &&
    w614.S0.reg .rdx == some (.load 0 208 8) && w614.S0.reg .rsi == some (.load 0 160 8) &&
    w614.S0.reg .rsp == some (.ptr 0 32) && w614.S0.reg .r14 == some (.load 0 120 8) &&
    w614.S0.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) && loadSym w614.S0.mem 1 416 8 == .load 0 208 8 &&
    loadSym w614.S0.mem 1 408 8 == .load 0 200 8 && loadSym w614.S0.mem 1 400 8 == .load 0 192 8 &&
    writesWithin w614.S0 [(1, 400, 424)] && w614.S0.regions == [2400, 424] &&
    keeps w614.S1 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] && w614.S1.reg .rax == some (.ptr 0 1760) &&
    w614.S1.reg .rcx == some (.lit 0) && w614.S1.reg .rdx == some (.load 0 208 8) &&
    w614.S1.reg .rsi == some (.load 0 160 8) && w614.S1.reg .rsp == some (.ptr 0 32) &&
    w614.S1.reg .r14 == some (.load 0 120 8) && w614.S1.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    loadSym w614.S1.mem 0 720 8 == .lit 0 && loadSym w614.S1.mem 0 712 8 == .lit 0 &&
    loadSym w614.S1.mem 0 704 8 == .lit 0 && loadSym w614.S1.mem 0 1784 8 == .load 0 456 8 &&
    loadSym w614.S1.mem 0 1776 8 == .load 0 448 8 && loadSym w614.S1.mem 0 1768 8 == .load 0 440 8 &&
    loadSym w614.S1.mem 0 1760 8 == .load 0 432 8 && loadSym w614.S1.mem 0 1816 8 == .load 0 488 8 &&
    loadSym w614.S1.mem 0 1808 8 == .load 0 480 8 && loadSym w614.S1.mem 0 1800 8 == .load 0 472 8 &&
    loadSym w614.S1.mem 0 1792 8 == .load 0 464 8 && loadSym w614.S1.mem 0 1824 8 == .load 0 496 8 &&
    loadSym w614.S1.mem 1 416 8 == .load 0 208 8 && loadSym w614.S1.mem 1 408 8 == .load 0 200 8 &&
    loadSym w614.S1.mem 1 400 8 == .load 0 192 8 &&
    writesWithin w614.S1 [(0, 704, 728), (0, 1760, 1832), (1, 400, 424)] && w614.S1.regions == [2400, 424] &&
    keeps w614.S2 [.rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w614.S2.reg .rax == some (.lit 12297829382473034411) &&
    w614.S2.reg .rbx == some (.bin .shr .W64 (.bin .mulhi .W64 (.lit 12297829382473034411) (.bin .sub .W64 (.lit 96)
      (.load 0 160 8))) (.lit 5)) && w614.S2.reg .rcx == some (.load 0 496 8) &&
    w614.S2.reg .rdx == some (.bin .sub .W64 (.lit 96) (.load 0 160 8)) &&
    w614.S2.reg .rsi == some (.load 0 160 8) && w614.S2.reg .rsp == some (.ptr 0 32) &&
    w614.S2.reg .r14 == some (.load 0 120 8) && w614.S2.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    loadSym w614.S2.mem 0 1784 8 == .load 0 456 8 && loadSym w614.S2.mem 0 1776 8 == .load 0 448 8 &&
    loadSym w614.S2.mem 0 1768 8 == .load 0 440 8 && loadSym w614.S2.mem 0 1760 8 == .load 0 432 8 &&
    loadSym w614.S2.mem 0 1816 8 == .load 0 488 8 && loadSym w614.S2.mem 0 1808 8 == .load 0 480 8 &&
    loadSym w614.S2.mem 0 1800 8 == .load 0 472 8 && loadSym w614.S2.mem 0 1792 8 == .load 0 464 8 &&
    loadSym w614.S2.mem 0 1824 8 == .load 0 496 8 && loadSym w614.S2.mem 1 416 8 == .load 0 208 8 &&
    loadSym w614.S2.mem 1 408 8 == .load 0 200 8 && loadSym w614.S2.mem 1 400 8 == .load 0 192 8 &&
    writesWithin w614.S2 [(0, 1760, 1832), (1, 400, 424)] && w614.S2.regions == [2400, 424]) = true := by
  decide +kernel

theorem w640_ok : (csOk w640.S0 && keeps w640.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w640.S0.reg .rdi == some (.reg .r14) && w640.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w640.S0.mem 0 24 8 == .retAddr && writesWithin w640.S0 [(0, 24, 32)] &&
    w640.S0.regions == [2400]) = true := by
  decide +kernel

theorem w644_ok : (keeps w644.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w644.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w644.S0.reg .rsp == some (.ptr 0 32) &&
    w644.S0.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) && w644.S0.mem == [] &&
    w644.S0.regions == [2400] && keeps w644.S1 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w644.S1.reg .rax == some (.ptr 0 1760) && w644.S1.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) &&
    w644.S1.reg .rcx == some (.lit 0) && w644.S1.reg .rsp == some (.ptr 0 32) &&
    w644.S1.reg .r14 == some (.bin .add .W64 (.lit 48) (.reg .r14)) && loadSym w644.S1.mem 0 720 8 == .lit 0 &&
    loadSym w644.S1.mem 0 712 8 == .lit 0 && loadSym w644.S1.mem 0 704 8 == .lit 0 &&
    writesWithin w644.S1 [(0, 704, 728)] && w644.S1.regions == [2400]) = true := by
  decide +kernel

theorem w653_ok : (csOk w653.S0 && keeps w653.S0 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w653.S0.reg .rax == some (.bin .add .W64 (.lit 24) (.reg .rax)) &&
    w653.S0.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && w653.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w653.S0.mem 1 672 8 == .reg .rax && writesWithin w653.S0 [(1, 672, 680)] &&
    w653.S0.regions == [2400, 680] &&
    keeps w653.S1 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w653.S1.reg .rax == some (.load 0 720 8) && w653.S1.reg .rbx == some (.ptr 0 432) &&
    w653.S1.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && w653.S1.reg .rsp == some (.ptr 0 32) &&
    w653.S1.reg .r13 == some (.lit 0) && loadSym w653.S1.mem 0 440 8 == .load 0 712 8 &&
    loadSym w653.S1.mem 0 432 8 == .load 0 704 8 && loadSym w653.S1.mem 0 448 8 == .load 0 720 8 &&
    loadSym w653.S1.mem 1 672 8 == .reg .rax && writesWithin w653.S1 [(0, 432, 456), (1, 672, 680)] &&
    w653.S1.regions == [2400, 680]) = true := by
  decide +kernel

theorem w665_ok0 : (csOk w665.S0 && keeps w665.S0 [.rax, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w665.S0.reg .rcx == some (.load 1 0 8) && w665.S0.reg .rdx == some (.load 2 16 8) &&
    w665.S0.reg .rsp == some (.ptr 0 32) && w665.S0.mem == [] && w665.S0.regions == [2400, 8, 24, 8, 48, 688]) = true
      := by
  decide +kernel

theorem w665_ok1 : (keeps w665.S1 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w665.S1.reg .rax == some (.bin .shl .W64 (.bin .add .W64 (.bin .add .W64 (.load 2 16 8) (.lit
      18446744073709551615)) (.bin .mul .W64 (.bin .add .W64 (.load 2 16 8) (.lit 18446744073709551615)) (.lit 2)))
      (.lit 4)) &&
    w665.S1.reg .rcx == some (.load 1 0 8) && w665.S1.reg .rdx == some (.load 2 16 8) &&
    w665.S1.reg .rsp == some (.ptr 0 32) && w665.S1.reg .r14 == some (.load 2 8 8) &&
    w665.S1.reg .r15 == some (.load 3 0 8) &&
    loadSym w665.S1.mem 2 16 8 == .bin .add .W64 (.load 2 16 8) (.lit 18446744073709551615) &&
    writesWithin w665.S1 [(2, 16, 24)] && w665.S1.regions == [2400, 8, 24, 8, 48, 688]) = true := by
  decide +kernel

theorem w665_ok2 : (keeps w665.S2 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w665.S2.reg .rax == some (.bin .shl .W64 (.reg .r13) (.lit 4)) &&
    w665.S2.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && w665.S2.reg .rcx == some (.load 2 16 8) &&
    w665.S2.reg .rdx == some (.load 2 16 8) && w665.S2.reg .rsp == some (.ptr 0 32) &&
    w665.S2.reg .r12 == some (.lit 0) && w665.S2.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    w665.S2.reg .r15 == some (.lit 1) && loadSym w665.S2.mem 5 680 8 == .lit 0 &&
    loadSym w665.S2.mem 5 672 8 == .lit 1 && loadSym w665.S2.mem 2 16 8 == .load 2 16 8 &&
    loadSym w665.S2.mem 4 40 8 == .lit 0 && loadSym w665.S2.mem 4 32 8 == .lit 8 &&
    loadSym w665.S2.mem 4 24 8 == .lit 0 && loadSym w665.S2.mem 4 16 8 == .load 4 16 8 &&
    loadSym w665.S2.mem 4 8 8 == .load 4 8 8 && loadSym w665.S2.mem 4 0 8 == .load 3 0 8 &&
    loadSym w665.S2.mem 0 64 8 == .load 4 8 8 && loadSym w665.S2.mem 0 40 8 == .reg .rbx &&
    loadSym w665.S2.mem 0 144 8 == .reg .r13 && loadSym w665.S2.mem 0 48 8 == .load 3 0 8 &&
    loadSym w665.S2.mem 0 56 8 == .load 4 16 8 && loadSym w665.S2.mem 0 88 8 == .load 1 0 8 &&
    loadSym w665.S2.mem 0 72 8 == .load 2 16 8 &&
    writesWithin w665.S2 [(0, 40, 80), (0, 88, 96), (0, 144, 152), (2, 16, 24), (4, 0, 48), (5, 672, 688)] &&
    w665.S2.regions == [2400, 8, 24, 8, 48, 688]) = true := by
  decide +kernel

theorem w665_ok3 : (keeps w665.S3 [.rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w665.S3.reg .rax == some (.bin .shl .W64 (.reg .r13) (.lit 4)) &&
    w665.S3.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && w665.S3.reg .rcx == some (.load 2 16 8) &&
    w665.S3.reg .rdx == some (.load 2 16 8) && w665.S3.reg .rsi == some (.load 0 704 8) &&
    w665.S3.reg .rsp == some (.ptr 0 32) && w665.S3.reg .r12 == some (.lit 0) &&
    w665.S3.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w665.S3.reg .r15 == some (.lit 1) &&
    loadSym w665.S3.mem 5 680 8 == .lit 0 && loadSym w665.S3.mem 5 672 8 == .lit 1 &&
    loadSym w665.S3.mem 2 16 8 == .load 2 16 8 && loadSym w665.S3.mem 4 40 8 == .lit 0 &&
    loadSym w665.S3.mem 4 32 8 == .lit 8 && loadSym w665.S3.mem 4 24 8 == .lit 0 &&
    loadSym w665.S3.mem 4 16 8 == .load 4 16 8 && loadSym w665.S3.mem 4 8 8 == .load 4 8 8 &&
    loadSym w665.S3.mem 4 0 8 == .load 3 0 8 && loadSym w665.S3.mem 0 64 8 == .load 4 8 8 &&
    loadSym w665.S3.mem 0 40 8 == .reg .rbx && loadSym w665.S3.mem 0 144 8 == .reg .r13 &&
    loadSym w665.S3.mem 0 48 8 == .load 3 0 8 && loadSym w665.S3.mem 0 56 8 == .load 4 16 8 &&
    loadSym w665.S3.mem 0 88 8 == .load 1 0 8 && loadSym w665.S3.mem 0 72 8 == .load 2 16 8 &&
    writesWithin w665.S3 [(0, 40, 80), (0, 88, 96), (0, 144, 152), (2, 16, 24), (4, 0, 48), (5, 672, 688)] &&
    w665.S3.regions == [2400, 8, 24, 8, 48, 688]) = true := by
  decide +kernel

theorem w665_ok4 : (keeps w665.S4 [.rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w665.S4.reg .rax == some (.bin .shl .W64 (.reg .r13) (.lit 4)) &&
    w665.S4.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && w665.S4.reg .rcx == some (.load 2 16 8) &&
    w665.S4.reg .rdx == some (.load 0 712 8) && w665.S4.reg .rsi == some (.load 0 704 8) &&
    w665.S4.reg .rsp == some (.ptr 0 32) && w665.S4.reg .r12 == some (.lit 0) &&
    w665.S4.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w665.S4.reg .r15 == some (.lit 1) &&
    loadSym w665.S4.mem 5 680 8 == .lit 0 && loadSym w665.S4.mem 5 672 8 == .lit 1 &&
    loadSym w665.S4.mem 2 16 8 == .load 2 16 8 && loadSym w665.S4.mem 4 40 8 == .lit 0 &&
    loadSym w665.S4.mem 4 32 8 == .lit 8 && loadSym w665.S4.mem 4 24 8 == .lit 0 &&
    loadSym w665.S4.mem 4 16 8 == .load 4 16 8 && loadSym w665.S4.mem 4 8 8 == .load 4 8 8 &&
    loadSym w665.S4.mem 4 0 8 == .load 3 0 8 && loadSym w665.S4.mem 0 64 8 == .load 4 8 8 &&
    loadSym w665.S4.mem 0 40 8 == .reg .rbx && loadSym w665.S4.mem 0 144 8 == .reg .r13 &&
    loadSym w665.S4.mem 0 48 8 == .load 3 0 8 && loadSym w665.S4.mem 0 56 8 == .load 4 16 8 &&
    loadSym w665.S4.mem 0 88 8 == .load 1 0 8 && loadSym w665.S4.mem 0 72 8 == .load 2 16 8 &&
    writesWithin w665.S4 [(0, 40, 80), (0, 88, 96), (0, 144, 152), (2, 16, 24), (4, 0, 48), (5, 672, 688)] &&
    w665.S4.regions == [2400, 8, 24, 8, 48, 688]) = true := by
  decide +kernel

theorem w665_ok5 : (keeps w665.S5 [.rbp, .r8, .r9, .r10, .r11] &&
    w665.S5.reg .rax == some (.bin .shl .W64 (.reg .r13) (.lit 4)) && w665.S5.reg .rbx == some (.load 0 736 8) &&
    w665.S5.reg .rcx == some (.load 2 16 8) && w665.S5.reg .rdx == some (.load 0 712 8) &&
    w665.S5.reg .rsi == some (.load 0 704 8) && w665.S5.reg .rdi == some (.load 0 80 8) &&
    w665.S5.reg .rsp == some (.ptr 0 24) && w665.S5.reg .r12 == some (.lit 0) &&
    w665.S5.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w665.S5.reg .r14 == some (.load 0 744 8) &&
    w665.S5.reg .r15 == some (.load 0 80 8) && loadSym w665.S5.mem 0 24 8 == .retAddr &&
    loadSym w665.S5.mem 5 680 8 == .lit 0 && loadSym w665.S5.mem 5 672 8 == .lit 1 &&
    loadSym w665.S5.mem 2 16 8 == .load 2 16 8 && loadSym w665.S5.mem 4 40 8 == .lit 0 &&
    loadSym w665.S5.mem 4 32 8 == .lit 8 && loadSym w665.S5.mem 4 24 8 == .lit 0 &&
    loadSym w665.S5.mem 4 16 8 == .load 4 16 8 && loadSym w665.S5.mem 4 8 8 == .load 4 8 8 &&
    loadSym w665.S5.mem 4 0 8 == .load 3 0 8 && loadSym w665.S5.mem 0 64 8 == .load 4 8 8 &&
    loadSym w665.S5.mem 0 40 8 == .reg .rbx && loadSym w665.S5.mem 0 144 8 == .reg .r13 &&
    loadSym w665.S5.mem 0 48 8 == .load 3 0 8 && loadSym w665.S5.mem 0 56 8 == .load 4 16 8 &&
    loadSym w665.S5.mem 0 88 8 == .load 1 0 8 && loadSym w665.S5.mem 0 72 8 == .load 2 16 8 &&
    writesWithin w665.S5 [(0, 24, 32), (0, 40, 80), (0, 88, 96), (0, 144, 152), (2, 16, 24), (4, 0, 48), (5, 672,
      688)] &&
    w665.S5.regions == [2400, 8, 24, 8, 48, 688]) = true := by
  decide +kernel

theorem w665_ok6 : (keeps w665.S6 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w665.S6.reg .rax == some (.bin .shl .W64 (.reg .r13) (.lit 4)) &&
    w665.S6.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && w665.S6.reg .rcx == some (.load 1 0 8) &&
    w665.S6.reg .rdx == some (.load 2 16 8) && w665.S6.reg .rsp == some (.ptr 0 32) &&
    w665.S6.reg .r12 == some (.lit 0) && w665.S6.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    w665.S6.reg .r15 == some (.lit 1) && loadSym w665.S6.mem 5 680 8 == .lit 0 &&
    loadSym w665.S6.mem 5 672 8 == .lit 1 && loadSym w665.S6.mem 0 64 8 == .load 4 8 8 &&
    loadSym w665.S6.mem 0 40 8 == .reg .rbx && loadSym w665.S6.mem 0 144 8 == .reg .r13 &&
    loadSym w665.S6.mem 0 48 8 == .load 3 0 8 && loadSym w665.S6.mem 0 56 8 == .load 4 16 8 &&
    loadSym w665.S6.mem 0 88 8 == .load 1 0 8 && loadSym w665.S6.mem 0 72 8 == .load 2 16 8 &&
    loadSym w665.S6.mem 2 16 8 == .bin .add .W64 (.load 2 16 8) (.lit 18446744073709551615) &&
    writesWithin w665.S6 [(0, 40, 80), (0, 88, 96), (0, 144, 152), (2, 16, 24), (5, 672, 688)] &&
    w665.S6.regions == [2400, 8, 24, 8, 48, 688]) = true := by
  decide +kernel

theorem w665_ok7 : (keeps w665.S7 [.rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w665.S7.reg .rax == some (.bin .shl .W64 (.reg .r13) (.lit 4)) &&
    w665.S7.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && w665.S7.reg .rcx == some (.load 1 0 8) &&
    w665.S7.reg .rdx == some (.load 2 16 8) && w665.S7.reg .rsi == some (.load 0 704 8) &&
    w665.S7.reg .rsp == some (.ptr 0 32) && w665.S7.reg .r12 == some (.lit 0) &&
    w665.S7.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w665.S7.reg .r15 == some (.lit 1) &&
    loadSym w665.S7.mem 5 680 8 == .lit 0 && loadSym w665.S7.mem 5 672 8 == .lit 1 &&
    loadSym w665.S7.mem 0 64 8 == .load 4 8 8 && loadSym w665.S7.mem 0 40 8 == .reg .rbx &&
    loadSym w665.S7.mem 0 144 8 == .reg .r13 && loadSym w665.S7.mem 0 48 8 == .load 3 0 8 &&
    loadSym w665.S7.mem 0 56 8 == .load 4 16 8 && loadSym w665.S7.mem 0 88 8 == .load 1 0 8 &&
    loadSym w665.S7.mem 0 72 8 == .load 2 16 8 &&
    loadSym w665.S7.mem 2 16 8 == .bin .add .W64 (.load 2 16 8) (.lit 18446744073709551615) &&
    writesWithin w665.S7 [(0, 40, 80), (0, 88, 96), (0, 144, 152), (2, 16, 24), (5, 672, 688)] &&
    w665.S7.regions == [2400, 8, 24, 8, 48, 688]) = true := by
  decide +kernel

theorem w665_ok8 : (keeps w665.S8 [.rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w665.S8.reg .rax == some (.bin .shl .W64 (.reg .r13) (.lit 4)) &&
    w665.S8.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && w665.S8.reg .rcx == some (.load 1 0 8) &&
    w665.S8.reg .rdx == some (.load 0 712 8) && w665.S8.reg .rsi == some (.load 0 704 8) &&
    w665.S8.reg .rsp == some (.ptr 0 32) && w665.S8.reg .r12 == some (.lit 0) &&
    w665.S8.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w665.S8.reg .r15 == some (.lit 1) &&
    loadSym w665.S8.mem 5 680 8 == .lit 0 && loadSym w665.S8.mem 5 672 8 == .lit 1 &&
    loadSym w665.S8.mem 0 64 8 == .load 4 8 8 && loadSym w665.S8.mem 0 40 8 == .reg .rbx &&
    loadSym w665.S8.mem 0 144 8 == .reg .r13 && loadSym w665.S8.mem 0 48 8 == .load 3 0 8 &&
    loadSym w665.S8.mem 0 56 8 == .load 4 16 8 && loadSym w665.S8.mem 0 88 8 == .load 1 0 8 &&
    loadSym w665.S8.mem 0 72 8 == .load 2 16 8 &&
    loadSym w665.S8.mem 2 16 8 == .bin .add .W64 (.load 2 16 8) (.lit 18446744073709551615) &&
    writesWithin w665.S8 [(0, 40, 80), (0, 88, 96), (0, 144, 152), (2, 16, 24), (5, 672, 688)] &&
    w665.S8.regions == [2400, 8, 24, 8, 48, 688]) = true := by
  decide +kernel

theorem w665_ok9 : (keeps w665.S9 [.rbp, .r8, .r9, .r10, .r11] &&
    w665.S9.reg .rax == some (.bin .shl .W64 (.reg .r13) (.lit 4)) && w665.S9.reg .rbx == some (.load 0 736 8) &&
    w665.S9.reg .rcx == some (.load 1 0 8) && w665.S9.reg .rdx == some (.load 0 712 8) &&
    w665.S9.reg .rsi == some (.load 0 704 8) && w665.S9.reg .rdi == some (.load 0 80 8) &&
    w665.S9.reg .rsp == some (.ptr 0 24) && w665.S9.reg .r12 == some (.lit 0) &&
    w665.S9.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w665.S9.reg .r14 == some (.load 0 744 8) &&
    w665.S9.reg .r15 == some (.load 0 80 8) && loadSym w665.S9.mem 0 24 8 == .retAddr &&
    loadSym w665.S9.mem 5 680 8 == .lit 0 && loadSym w665.S9.mem 5 672 8 == .lit 1 &&
    loadSym w665.S9.mem 0 64 8 == .load 4 8 8 && loadSym w665.S9.mem 0 40 8 == .reg .rbx &&
    loadSym w665.S9.mem 0 144 8 == .reg .r13 && loadSym w665.S9.mem 0 48 8 == .load 3 0 8 &&
    loadSym w665.S9.mem 0 56 8 == .load 4 16 8 && loadSym w665.S9.mem 0 88 8 == .load 1 0 8 &&
    loadSym w665.S9.mem 0 72 8 == .load 2 16 8 &&
    loadSym w665.S9.mem 2 16 8 == .bin .add .W64 (.load 2 16 8) (.lit 18446744073709551615) &&
    writesWithin w665.S9 [(0, 24, 32), (0, 40, 80), (0, 88, 96), (0, 144, 152), (2, 16, 24), (5, 672, 688)] &&
    w665.S9.regions == [2400, 8, 24, 8, 48, 688]) = true := by
  decide +kernel

theorem w665_ok10 : (keeps w665.S10 [.rbx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w665.S10.reg .rax == some (.load 4 16 8) && w665.S10.reg .rcx == some (.load 1 0 8) &&
    w665.S10.reg .rdx == some (.load 2 16 8) && w665.S10.reg .rdi == some (.load 4 8 8) &&
    w665.S10.reg .rsp == some (.ptr 0 24) && w665.S10.reg .r12 == some (.lit 0) &&
    w665.S10.reg .r15 == some (.lit 1) && loadSym w665.S10.mem 0 24 8 == .retAddr &&
    loadSym w665.S10.mem 0 64 8 == .load 4 8 8 && loadSym w665.S10.mem 0 40 8 == .reg .rbx &&
    loadSym w665.S10.mem 0 144 8 == .reg .r13 && loadSym w665.S10.mem 0 48 8 == .load 3 0 8 &&
    loadSym w665.S10.mem 0 56 8 == .load 4 16 8 && loadSym w665.S10.mem 0 88 8 == .load 1 0 8 &&
    loadSym w665.S10.mem 0 72 8 == .load 2 16 8 &&
    loadSym w665.S10.mem 2 16 8 == .bin .add .W64 (.load 2 16 8) (.lit 18446744073709551615) &&
    writesWithin w665.S10 [(0, 24, 32), (0, 40, 80), (0, 88, 96), (0, 144, 152), (2, 16, 24)] &&
    w665.S10.regions == [2400, 8, 24, 8, 48, 688]) = true := by
  decide +kernel

theorem w665_ok11 : (keeps w665.S11 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w665.S11.reg .rax == some (.load 4 16 8) && w665.S11.reg .rbx == some (.bin .add .W64 (.load 4 8 8) (.lit 8)) &&
    w665.S11.reg .rcx == some (.load 1 0 8) && w665.S11.reg .rdx == some (.load 2 16 8) &&
    w665.S11.reg .rsp == some (.ptr 0 32) && w665.S11.reg .r12 == some (.lit 0) &&
    w665.S11.reg .r13 == some (.load 4 16 8) && w665.S11.reg .r15 == some (.lit 1) &&
    loadSym w665.S11.mem 0 64 8 == .load 4 8 8 && loadSym w665.S11.mem 0 40 8 == .reg .rbx &&
    loadSym w665.S11.mem 0 144 8 == .reg .r13 && loadSym w665.S11.mem 0 48 8 == .load 3 0 8 &&
    loadSym w665.S11.mem 0 56 8 == .load 4 16 8 && loadSym w665.S11.mem 0 88 8 == .load 1 0 8 &&
    loadSym w665.S11.mem 0 72 8 == .load 2 16 8 &&
    loadSym w665.S11.mem 2 16 8 == .bin .add .W64 (.load 2 16 8) (.lit 18446744073709551615) &&
    writesWithin w665.S11 [(0, 40, 80), (0, 88, 96), (0, 144, 152), (2, 16, 24)] &&
    w665.S11.regions == [2400, 8, 24, 8, 48, 688]) = true := by
  decide +kernel

theorem w665_ok12 : (keeps w665.S12 [.rbx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w665.S12.reg .rax == some (.load 4 16 8) && w665.S12.reg .rcx == some (.load 1 0 8) &&
    w665.S12.reg .rdx == some (.load 2 16 8) && w665.S12.reg .rdi == some (.load 4 32 8) &&
    w665.S12.reg .rsp == some (.ptr 0 24) && w665.S12.reg .r12 == some (.load 4 8 8) &&
    w665.S12.reg .r15 == some (.load 3 0 8) && loadSym w665.S12.mem 0 24 8 == .retAddr &&
    loadSym w665.S12.mem 0 56 8 == .load 4 16 8 && loadSym w665.S12.mem 0 88 8 == .load 1 0 8 &&
    loadSym w665.S12.mem 0 72 8 == .load 2 16 8 &&
    loadSym w665.S12.mem 2 16 8 == .bin .add .W64 (.load 2 16 8) (.lit 18446744073709551615) &&
    writesWithin w665.S12 [(0, 24, 32), (0, 56, 64), (0, 72, 80), (0, 88, 96), (2, 16, 24)] &&
    w665.S12.regions == [2400, 8, 24, 8, 48, 688]) = true := by
  decide +kernel

theorem w689_ok : (keeps w689.S0 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w689.S0.reg .rax == some (.bin .shl .W64 (.reg .r13) (.lit 4)) &&
    w689.S0.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && w689.S0.reg .rcx == some (.load 0 72 8) &&
    w689.S0.reg .rsp == some (.ptr 0 32) && w689.S0.reg .r12 == some (.lit 0) &&
    w689.S0.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w689.S0.reg .r15 == some (.lit 1) &&
    loadSym w689.S0.mem 2 680 8 == .lit 0 && loadSym w689.S0.mem 2 672 8 == .lit 1 &&
    loadSym w689.S0.mem 3 16 8 == .load 0 72 8 && loadSym w689.S0.mem 1 40 8 == .lit 0 &&
    loadSym w689.S0.mem 1 32 8 == .lit 8 && loadSym w689.S0.mem 1 24 8 == .lit 0 &&
    loadSym w689.S0.mem 1 16 8 == .load 0 56 8 && loadSym w689.S0.mem 1 8 8 == .reg .r12 &&
    loadSym w689.S0.mem 1 0 8 == .reg .r15 && loadSym w689.S0.mem 0 64 8 == .reg .r12 &&
    loadSym w689.S0.mem 0 40 8 == .reg .rbx && loadSym w689.S0.mem 0 144 8 == .reg .r13 &&
    loadSym w689.S0.mem 0 48 8 == .reg .r15 &&
    writesWithin w689.S0 [(0, 40, 56), (0, 64, 72), (0, 144, 152), (1, 0, 48), (2, 672, 688), (3, 16, 24)] &&
    w689.S0.regions == [2400, 48, 688, 24] && keeps w689.S1 [.rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w689.S1.reg .rax == some (.bin .shl .W64 (.reg .r13) (.lit 4)) &&
    w689.S1.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && w689.S1.reg .rcx == some (.load 0 72 8) &&
    w689.S1.reg .rsi == some (.load 0 704 8) && w689.S1.reg .rsp == some (.ptr 0 32) &&
    w689.S1.reg .r12 == some (.lit 0) && w689.S1.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    w689.S1.reg .r15 == some (.lit 1) && loadSym w689.S1.mem 2 680 8 == .lit 0 &&
    loadSym w689.S1.mem 2 672 8 == .lit 1 && loadSym w689.S1.mem 3 16 8 == .load 0 72 8 &&
    loadSym w689.S1.mem 1 40 8 == .lit 0 && loadSym w689.S1.mem 1 32 8 == .lit 8 &&
    loadSym w689.S1.mem 1 24 8 == .lit 0 && loadSym w689.S1.mem 1 16 8 == .load 0 56 8 &&
    loadSym w689.S1.mem 1 8 8 == .reg .r12 && loadSym w689.S1.mem 1 0 8 == .reg .r15 &&
    loadSym w689.S1.mem 0 64 8 == .reg .r12 && loadSym w689.S1.mem 0 40 8 == .reg .rbx &&
    loadSym w689.S1.mem 0 144 8 == .reg .r13 && loadSym w689.S1.mem 0 48 8 == .reg .r15 &&
    writesWithin w689.S1 [(0, 40, 56), (0, 64, 72), (0, 144, 152), (1, 0, 48), (2, 672, 688), (3, 16, 24)] &&
    w689.S1.regions == [2400, 48, 688, 24] && keeps w689.S2 [.rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w689.S2.reg .rax == some (.bin .shl .W64 (.reg .r13) (.lit 4)) &&
    w689.S2.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && w689.S2.reg .rcx == some (.load 0 72 8) &&
    w689.S2.reg .rdx == some (.load 0 712 8) && w689.S2.reg .rsi == some (.load 0 704 8) &&
    w689.S2.reg .rsp == some (.ptr 0 32) && w689.S2.reg .r12 == some (.lit 0) &&
    w689.S2.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w689.S2.reg .r15 == some (.lit 1) &&
    loadSym w689.S2.mem 2 680 8 == .lit 0 && loadSym w689.S2.mem 2 672 8 == .lit 1 &&
    loadSym w689.S2.mem 3 16 8 == .load 0 72 8 && loadSym w689.S2.mem 1 40 8 == .lit 0 &&
    loadSym w689.S2.mem 1 32 8 == .lit 8 && loadSym w689.S2.mem 1 24 8 == .lit 0 &&
    loadSym w689.S2.mem 1 16 8 == .load 0 56 8 && loadSym w689.S2.mem 1 8 8 == .reg .r12 &&
    loadSym w689.S2.mem 1 0 8 == .reg .r15 && loadSym w689.S2.mem 0 64 8 == .reg .r12 &&
    loadSym w689.S2.mem 0 40 8 == .reg .rbx && loadSym w689.S2.mem 0 144 8 == .reg .r13 &&
    loadSym w689.S2.mem 0 48 8 == .reg .r15 &&
    writesWithin w689.S2 [(0, 40, 56), (0, 64, 72), (0, 144, 152), (1, 0, 48), (2, 672, 688), (3, 16, 24)] &&
    w689.S2.regions == [2400, 48, 688, 24] && keeps w689.S3 [.rbp, .r8, .r9, .r10, .r11] &&
    w689.S3.reg .rax == some (.bin .shl .W64 (.reg .r13) (.lit 4)) && w689.S3.reg .rbx == some (.load 0 736 8) &&
    w689.S3.reg .rcx == some (.load 0 72 8) && w689.S3.reg .rdx == some (.load 0 712 8) &&
    w689.S3.reg .rsi == some (.load 0 704 8) && w689.S3.reg .rdi == some (.load 0 80 8) &&
    w689.S3.reg .rsp == some (.ptr 0 24) && w689.S3.reg .r12 == some (.lit 0) &&
    w689.S3.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w689.S3.reg .r14 == some (.load 0 744 8) &&
    w689.S3.reg .r15 == some (.load 0 80 8) && loadSym w689.S3.mem 0 24 8 == .retAddr &&
    loadSym w689.S3.mem 2 680 8 == .lit 0 && loadSym w689.S3.mem 2 672 8 == .lit 1 &&
    loadSym w689.S3.mem 3 16 8 == .load 0 72 8 && loadSym w689.S3.mem 1 40 8 == .lit 0 &&
    loadSym w689.S3.mem 1 32 8 == .lit 8 && loadSym w689.S3.mem 1 24 8 == .lit 0 &&
    loadSym w689.S3.mem 1 16 8 == .load 0 56 8 && loadSym w689.S3.mem 1 8 8 == .reg .r12 &&
    loadSym w689.S3.mem 1 0 8 == .reg .r15 && loadSym w689.S3.mem 0 64 8 == .reg .r12 &&
    loadSym w689.S3.mem 0 40 8 == .reg .rbx && loadSym w689.S3.mem 0 144 8 == .reg .r13 &&
    loadSym w689.S3.mem 0 48 8 == .reg .r15 &&
writesWithin w689.S3 [(0, 24, 32), (0, 40, 56), (0, 64, 72), (0, 144, 152), (1, 0, 48), (2, 672, 688), (3, 16, 24)] &&
    w689.S3.regions == [2400, 48, 688, 24] &&
    keeps w689.S4 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w689.S4.reg .rax == some (.bin .shl .W64 (.reg .r13) (.lit 4)) &&
    w689.S4.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && w689.S4.reg .rsp == some (.ptr 0 32) &&
    w689.S4.reg .r12 == some (.lit 0) && w689.S4.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    w689.S4.reg .r15 == some (.lit 1) && loadSym w689.S4.mem 2 680 8 == .lit 0 &&
    loadSym w689.S4.mem 2 672 8 == .lit 1 && loadSym w689.S4.mem 0 64 8 == .reg .r12 &&
    loadSym w689.S4.mem 0 40 8 == .reg .rbx && loadSym w689.S4.mem 0 144 8 == .reg .r13 &&
    loadSym w689.S4.mem 0 48 8 == .reg .r15 &&
    writesWithin w689.S4 [(0, 40, 56), (0, 64, 72), (0, 144, 152), (2, 672, 688)] &&
    w689.S4.regions == [2400, 48, 688, 24] && keeps w689.S5 [.rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w689.S5.reg .rax == some (.bin .shl .W64 (.reg .r13) (.lit 4)) &&
    w689.S5.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && w689.S5.reg .rsi == some (.load 0 704 8) &&
    w689.S5.reg .rsp == some (.ptr 0 32) && w689.S5.reg .r12 == some (.lit 0) &&
    w689.S5.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w689.S5.reg .r15 == some (.lit 1) &&
    loadSym w689.S5.mem 2 680 8 == .lit 0 && loadSym w689.S5.mem 2 672 8 == .lit 1 &&
    loadSym w689.S5.mem 0 64 8 == .reg .r12 && loadSym w689.S5.mem 0 40 8 == .reg .rbx &&
    loadSym w689.S5.mem 0 144 8 == .reg .r13 && loadSym w689.S5.mem 0 48 8 == .reg .r15 &&
    writesWithin w689.S5 [(0, 40, 56), (0, 64, 72), (0, 144, 152), (2, 672, 688)] &&
    w689.S5.regions == [2400, 48, 688, 24] && keeps w689.S6 [.rcx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w689.S6.reg .rax == some (.bin .shl .W64 (.reg .r13) (.lit 4)) &&
    w689.S6.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && w689.S6.reg .rdx == some (.load 0 712 8) &&
    w689.S6.reg .rsi == some (.load 0 704 8) && w689.S6.reg .rsp == some (.ptr 0 32) &&
    w689.S6.reg .r12 == some (.lit 0) && w689.S6.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    w689.S6.reg .r15 == some (.lit 1) && loadSym w689.S6.mem 2 680 8 == .lit 0 &&
    loadSym w689.S6.mem 2 672 8 == .lit 1 && loadSym w689.S6.mem 0 64 8 == .reg .r12 &&
    loadSym w689.S6.mem 0 40 8 == .reg .rbx && loadSym w689.S6.mem 0 144 8 == .reg .r13 &&
    loadSym w689.S6.mem 0 48 8 == .reg .r15 &&
    writesWithin w689.S6 [(0, 40, 56), (0, 64, 72), (0, 144, 152), (2, 672, 688)] &&
    w689.S6.regions == [2400, 48, 688, 24] && keeps w689.S7 [.rcx, .rbp, .r8, .r9, .r10, .r11] &&
    w689.S7.reg .rax == some (.bin .shl .W64 (.reg .r13) (.lit 4)) && w689.S7.reg .rbx == some (.load 0 736 8) &&
    w689.S7.reg .rdx == some (.load 0 712 8) && w689.S7.reg .rsi == some (.load 0 704 8) &&
    w689.S7.reg .rdi == some (.load 0 80 8) && w689.S7.reg .rsp == some (.ptr 0 24) &&
    w689.S7.reg .r12 == some (.lit 0) && w689.S7.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    w689.S7.reg .r14 == some (.load 0 744 8) && w689.S7.reg .r15 == some (.load 0 80 8) &&
    loadSym w689.S7.mem 0 24 8 == .retAddr && loadSym w689.S7.mem 2 680 8 == .lit 0 &&
    loadSym w689.S7.mem 2 672 8 == .lit 1 && loadSym w689.S7.mem 0 64 8 == .reg .r12 &&
    loadSym w689.S7.mem 0 40 8 == .reg .rbx && loadSym w689.S7.mem 0 144 8 == .reg .r13 &&
    loadSym w689.S7.mem 0 48 8 == .reg .r15 &&
    writesWithin w689.S7 [(0, 24, 32), (0, 40, 56), (0, 64, 72), (0, 144, 152), (2, 672, 688)] &&
    w689.S7.regions == [2400, 48, 688, 24] &&
    keeps w689.S8 [.rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w689.S8.reg .rax == some (.load 0 56 8) && w689.S8.reg .rdi == some (.reg .r12) &&
    w689.S8.reg .rsp == some (.ptr 0 24) && w689.S8.reg .r12 == some (.lit 0) && w689.S8.reg .r15 == some (.lit 1) &&
    loadSym w689.S8.mem 0 24 8 == .retAddr && loadSym w689.S8.mem 0 64 8 == .reg .r12 &&
    loadSym w689.S8.mem 0 40 8 == .reg .rbx && loadSym w689.S8.mem 0 144 8 == .reg .r13 &&
    loadSym w689.S8.mem 0 48 8 == .reg .r15 &&
    writesWithin w689.S8 [(0, 24, 32), (0, 40, 56), (0, 64, 72), (0, 144, 152)] &&
    w689.S8.regions == [2400, 48, 688, 24] &&
    keeps w689.S9 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w689.S9.reg .rax == some (.load 0 56 8) && w689.S9.reg .rbx == some (.bin .add .W64 (.reg .r12) (.lit 8)) &&
    w689.S9.reg .rsp == some (.ptr 0 32) && w689.S9.reg .r12 == some (.lit 0) &&
    w689.S9.reg .r13 == some (.load 0 56 8) && w689.S9.reg .r15 == some (.lit 1) &&
    loadSym w689.S9.mem 0 64 8 == .reg .r12 && loadSym w689.S9.mem 0 40 8 == .reg .rbx &&
    loadSym w689.S9.mem 0 144 8 == .reg .r13 && loadSym w689.S9.mem 0 48 8 == .reg .r15 &&
    writesWithin w689.S9 [(0, 40, 56), (0, 64, 72), (0, 144, 152)] &&
    w689.S9.regions == [2400, 48, 688, 24]) = true := by
  decide +kernel

theorem w701_ok : (csOk w701.S0 && keeps w701.S0 [.rax, .r8, .r9, .r10, .r11] &&
    w701.S0.reg .rcx == some (.load 1 8 8) && w701.S0.reg .rdx == some (.load 1 0 8) &&
    w701.S0.reg .rsi == some (.reg .r12) && w701.S0.reg .rdi == some (.reg .r15) &&
    w701.S0.reg .rsp == some (.ptr 0 24) && loadSym w701.S0.mem 0 24 8 == .retAddr &&
    writesWithin w701.S0 [(0, 24, 32)] && w701.S0.regions == [2400, 16]) = true := by
  decide +kernel

theorem w708_ok : (keeps w708.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w708.S0.reg .rbx == some (.bin .add .W64 (.lit 16) (.reg .rbx)) && w708.S0.reg .rsp == some (.ptr 0 32) &&
    w708.S0.reg .r12 == some (.reg .rdx) && w708.S0.reg .r13 == some (.bin .sub .W64 (.reg .r13) (.lit 1)) &&
    w708.S0.reg .r15 == some (.reg .rax) && w708.S0.mem == [] && w708.S0.regions == [2400, 48, 688, 24] &&
    keeps w708.S1 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w708.S1.reg .rax == some (.bin .shl .W64 (.load 0 144 8) (.lit 4)) &&
    w708.S1.reg .rbx == some (.bin .add .W64 (.lit 8) (.load 0 40 8)) && w708.S1.reg .rcx == some (.load 0 72 8) &&
    w708.S1.reg .rsp == some (.ptr 0 32) && w708.S1.reg .r12 == some (.reg .rdx) &&
    w708.S1.reg .r13 == some (.bin .add .W64 (.load 0 144 8) (.lit 1)) && w708.S1.reg .r15 == some (.reg .rax) &&
    loadSym w708.S1.mem 2 680 8 == .reg .rdx && loadSym w708.S1.mem 2 672 8 == .reg .rax &&
    loadSym w708.S1.mem 3 16 8 == .load 0 72 8 && loadSym w708.S1.mem 1 40 8 == .lit 0 &&
    loadSym w708.S1.mem 1 32 8 == .lit 8 && loadSym w708.S1.mem 1 24 8 == .lit 0 &&
    loadSym w708.S1.mem 1 16 8 == .load 0 56 8 && loadSym w708.S1.mem 1 8 8 == .load 0 64 8 &&
    loadSym w708.S1.mem 1 0 8 == .load 0 48 8 && writesWithin w708.S1 [(1, 0, 48), (2, 672, 688), (3, 16, 24)] &&
    w708.S1.regions == [2400, 48, 688, 24] && keeps w708.S2 [.rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w708.S2.reg .rax == some (.bin .shl .W64 (.load 0 144 8) (.lit 4)) &&
    w708.S2.reg .rbx == some (.bin .add .W64 (.lit 8) (.load 0 40 8)) && w708.S2.reg .rcx == some (.load 0 72 8) &&
    w708.S2.reg .rsi == some (.load 0 704 8) && w708.S2.reg .rsp == some (.ptr 0 32) &&
    w708.S2.reg .r12 == some (.reg .rdx) && w708.S2.reg .r13 == some (.bin .add .W64 (.load 0 144 8) (.lit 1)) &&
    w708.S2.reg .r15 == some (.reg .rax) && loadSym w708.S2.mem 2 680 8 == .reg .rdx &&
    loadSym w708.S2.mem 2 672 8 == .reg .rax && loadSym w708.S2.mem 3 16 8 == .load 0 72 8 &&
    loadSym w708.S2.mem 1 40 8 == .lit 0 && loadSym w708.S2.mem 1 32 8 == .lit 8 &&
    loadSym w708.S2.mem 1 24 8 == .lit 0 && loadSym w708.S2.mem 1 16 8 == .load 0 56 8 &&
    loadSym w708.S2.mem 1 8 8 == .load 0 64 8 && loadSym w708.S2.mem 1 0 8 == .load 0 48 8 &&
    writesWithin w708.S2 [(1, 0, 48), (2, 672, 688), (3, 16, 24)] && w708.S2.regions == [2400, 48, 688, 24] &&
    keeps w708.S3 [.rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w708.S3.reg .rax == some (.bin .shl .W64 (.load 0 144 8) (.lit 4)) &&
    w708.S3.reg .rbx == some (.bin .add .W64 (.lit 8) (.load 0 40 8)) && w708.S3.reg .rcx == some (.load 0 72 8) &&
    w708.S3.reg .rdx == some (.load 0 712 8) && w708.S3.reg .rsi == some (.load 0 704 8) &&
    w708.S3.reg .rsp == some (.ptr 0 32) && w708.S3.reg .r12 == some (.reg .rdx) &&
    w708.S3.reg .r13 == some (.bin .add .W64 (.load 0 144 8) (.lit 1)) && w708.S3.reg .r15 == some (.reg .rax) &&
    loadSym w708.S3.mem 2 680 8 == .reg .rdx && loadSym w708.S3.mem 2 672 8 == .reg .rax &&
    loadSym w708.S3.mem 3 16 8 == .load 0 72 8 && loadSym w708.S3.mem 1 40 8 == .lit 0 &&
    loadSym w708.S3.mem 1 32 8 == .lit 8 && loadSym w708.S3.mem 1 24 8 == .lit 0 &&
    loadSym w708.S3.mem 1 16 8 == .load 0 56 8 && loadSym w708.S3.mem 1 8 8 == .load 0 64 8 &&
    loadSym w708.S3.mem 1 0 8 == .load 0 48 8 && writesWithin w708.S3 [(1, 0, 48), (2, 672, 688), (3, 16, 24)] &&
    w708.S3.regions == [2400, 48, 688, 24] && keeps w708.S4 [.rbp, .r8, .r9, .r10, .r11] &&
    w708.S4.reg .rax == some (.bin .shl .W64 (.load 0 144 8) (.lit 4)) && w708.S4.reg .rbx == some (.load 0 736 8) &&
    w708.S4.reg .rcx == some (.load 0 72 8) && w708.S4.reg .rdx == some (.load 0 712 8) &&
    w708.S4.reg .rsi == some (.load 0 704 8) && w708.S4.reg .rdi == some (.load 0 80 8) &&
    w708.S4.reg .rsp == some (.ptr 0 24) && w708.S4.reg .r12 == some (.reg .rdx) &&
    w708.S4.reg .r13 == some (.bin .add .W64 (.load 0 144 8) (.lit 1)) && w708.S4.reg .r14 == some (.load 0 744 8) &&
    w708.S4.reg .r15 == some (.load 0 80 8) && loadSym w708.S4.mem 0 24 8 == .retAddr &&
    loadSym w708.S4.mem 2 680 8 == .reg .rdx && loadSym w708.S4.mem 2 672 8 == .reg .rax &&
    loadSym w708.S4.mem 3 16 8 == .load 0 72 8 && loadSym w708.S4.mem 1 40 8 == .lit 0 &&
    loadSym w708.S4.mem 1 32 8 == .lit 8 && loadSym w708.S4.mem 1 24 8 == .lit 0 &&
    loadSym w708.S4.mem 1 16 8 == .load 0 56 8 && loadSym w708.S4.mem 1 8 8 == .load 0 64 8 &&
    loadSym w708.S4.mem 1 0 8 == .load 0 48 8 &&
    writesWithin w708.S4 [(0, 24, 32), (1, 0, 48), (2, 672, 688), (3, 16, 24)] &&
    w708.S4.regions == [2400, 48, 688, 24] &&
    keeps w708.S5 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w708.S5.reg .rax == some (.bin .shl .W64 (.load 0 144 8) (.lit 4)) &&
    w708.S5.reg .rbx == some (.bin .add .W64 (.lit 8) (.load 0 40 8)) && w708.S5.reg .rsp == some (.ptr 0 32) &&
    w708.S5.reg .r12 == some (.reg .rdx) && w708.S5.reg .r13 == some (.bin .add .W64 (.load 0 144 8) (.lit 1)) &&
    w708.S5.reg .r15 == some (.reg .rax) && loadSym w708.S5.mem 2 680 8 == .reg .rdx &&
    loadSym w708.S5.mem 2 672 8 == .reg .rax && writesWithin w708.S5 [(2, 672, 688)] &&
    w708.S5.regions == [2400, 48, 688, 24] && keeps w708.S6 [.rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w708.S6.reg .rax == some (.bin .shl .W64 (.load 0 144 8) (.lit 4)) &&
    w708.S6.reg .rbx == some (.bin .add .W64 (.lit 8) (.load 0 40 8)) && w708.S6.reg .rsi == some (.load 0 704 8) &&
    w708.S6.reg .rsp == some (.ptr 0 32) && w708.S6.reg .r12 == some (.reg .rdx) &&
    w708.S6.reg .r13 == some (.bin .add .W64 (.load 0 144 8) (.lit 1)) && w708.S6.reg .r15 == some (.reg .rax) &&
    loadSym w708.S6.mem 2 680 8 == .reg .rdx && loadSym w708.S6.mem 2 672 8 == .reg .rax &&
    writesWithin w708.S6 [(2, 672, 688)] && w708.S6.regions == [2400, 48, 688, 24] &&
    keeps w708.S7 [.rcx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w708.S7.reg .rax == some (.bin .shl .W64 (.load 0 144 8) (.lit 4)) &&
    w708.S7.reg .rbx == some (.bin .add .W64 (.lit 8) (.load 0 40 8)) && w708.S7.reg .rdx == some (.load 0 712 8) &&
    w708.S7.reg .rsi == some (.load 0 704 8) && w708.S7.reg .rsp == some (.ptr 0 32) &&
    w708.S7.reg .r12 == some (.reg .rdx) && w708.S7.reg .r13 == some (.bin .add .W64 (.load 0 144 8) (.lit 1)) &&
    w708.S7.reg .r15 == some (.reg .rax) && loadSym w708.S7.mem 2 680 8 == .reg .rdx &&
    loadSym w708.S7.mem 2 672 8 == .reg .rax && writesWithin w708.S7 [(2, 672, 688)] &&
    w708.S7.regions == [2400, 48, 688, 24] && keeps w708.S8 [.rcx, .rbp, .r8, .r9, .r10, .r11] &&
    w708.S8.reg .rax == some (.bin .shl .W64 (.load 0 144 8) (.lit 4)) && w708.S8.reg .rbx == some (.load 0 736 8) &&
    w708.S8.reg .rdx == some (.load 0 712 8) && w708.S8.reg .rsi == some (.load 0 704 8) &&
    w708.S8.reg .rdi == some (.load 0 80 8) && w708.S8.reg .rsp == some (.ptr 0 24) &&
    w708.S8.reg .r12 == some (.reg .rdx) && w708.S8.reg .r13 == some (.bin .add .W64 (.load 0 144 8) (.lit 1)) &&
    w708.S8.reg .r14 == some (.load 0 744 8) && w708.S8.reg .r15 == some (.load 0 80 8) &&
    loadSym w708.S8.mem 0 24 8 == .retAddr && loadSym w708.S8.mem 2 680 8 == .reg .rdx &&
    loadSym w708.S8.mem 2 672 8 == .reg .rax && writesWithin w708.S8 [(0, 24, 32), (2, 672, 688)] &&
    w708.S8.regions == [2400, 48, 688, 24] &&
    keeps w708.S9 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w708.S9.reg .rbx == some (.load 0 40 8) && w708.S9.reg .rdi == some (.load 0 64 8) &&
    w708.S9.reg .rsp == some (.ptr 0 24) && w708.S9.reg .r12 == some (.reg .rdx) &&
    w708.S9.reg .r13 == some (.load 0 144 8) && w708.S9.reg .r15 == some (.reg .rax) &&
    loadSym w708.S9.mem 0 24 8 == .retAddr && writesWithin w708.S9 [(0, 24, 32)] &&
    w708.S9.regions == [2400, 48, 688, 24]) = true := by
  decide +kernel

theorem w727_ok : (keeps w727.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w727.S0.reg .rax == some (.bin .shl .W64 (.reg .r13) (.lit 4)) &&
    w727.S0.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && w727.S0.reg .rsp == some (.ptr 0 32) &&
    w727.S0.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && loadSym w727.S0.mem 1 680 8 == .reg .r12 &&
    loadSym w727.S0.mem 1 672 8 == .reg .r15 && writesWithin w727.S0 [(1, 672, 688)] &&
    w727.S0.regions == [2400, 688] &&
    keeps w727.S1 [.rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w727.S1.reg .rax == some (.bin .shl .W64 (.reg .r13) (.lit 4)) &&
    w727.S1.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && w727.S1.reg .rsi == some (.load 0 704 8) &&
    w727.S1.reg .rsp == some (.ptr 0 32) && w727.S1.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    loadSym w727.S1.mem 1 680 8 == .reg .r12 && loadSym w727.S1.mem 1 672 8 == .reg .r15 &&
    writesWithin w727.S1 [(1, 672, 688)] && w727.S1.regions == [2400, 688] &&
    keeps w727.S2 [.rcx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w727.S2.reg .rax == some (.bin .shl .W64 (.reg .r13) (.lit 4)) &&
    w727.S2.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && w727.S2.reg .rdx == some (.load 0 712 8) &&
    w727.S2.reg .rsi == some (.load 0 704 8) && w727.S2.reg .rsp == some (.ptr 0 32) &&
    w727.S2.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && loadSym w727.S2.mem 1 680 8 == .reg .r12 &&
    loadSym w727.S2.mem 1 672 8 == .reg .r15 && writesWithin w727.S2 [(1, 672, 688)] &&
    w727.S2.regions == [2400, 688] && keeps w727.S3 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w727.S3.reg .rax == some (.bin .shl .W64 (.reg .r13) (.lit 4)) && w727.S3.reg .rbx == some (.load 0 736 8) &&
    w727.S3.reg .rdx == some (.load 0 712 8) && w727.S3.reg .rsi == some (.load 0 704 8) &&
    w727.S3.reg .rdi == some (.load 0 80 8) && w727.S3.reg .rsp == some (.ptr 0 24) &&
    w727.S3.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w727.S3.reg .r14 == some (.load 0 744 8) &&
    w727.S3.reg .r15 == some (.load 0 80 8) && loadSym w727.S3.mem 0 24 8 == .retAddr &&
    loadSym w727.S3.mem 1 680 8 == .reg .r12 && loadSym w727.S3.mem 1 672 8 == .reg .r15 &&
    writesWithin w727.S3 [(0, 24, 32), (1, 672, 688)] && w727.S3.regions == [2400, 688]) = true := by
  decide +kernel

theorem w765_ok : (csOk w765.S0 && keeps w765.S0 [.rax, .rcx, .r8, .r9, .r10, .r11] &&
    w765.S0.reg .rdx == some (.reg .r14) && w765.S0.reg .rsi == some (.reg .rbx) &&
    w765.S0.reg .rdi == some (.reg .r15) && w765.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w765.S0.mem 0 24 8 == .retAddr && writesWithin w765.S0 [(0, 24, 32)] &&
    w765.S0.regions == [2400]) = true := by
  decide +kernel

theorem w769_ok : (keeps w769.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r15] &&
    w769.S0.reg .rax == some (.lit 8) && w769.S0.reg .rsp == some (.ptr 0 32) && w769.S0.reg .r12 == some (.lit 0) &&
    w769.S0.reg .r13 == some (.lit 0) && w769.S0.reg .r14 == some (.lit 0) && loadSym w769.S0.mem 0 64 8 == .lit 0 &&
    loadSym w769.S0.mem 0 96 8 == .lit 0 && loadSym w769.S0.mem 0 48 8 == .lit 8 &&
    writesWithin w769.S0 [(0, 48, 56), (0, 64, 72), (0, 96, 104)] && w769.S0.regions == [2400] &&
    keeps w769.S1 [.rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r15] && w769.S1.reg .rax == some (.lit 8) &&
    w769.S1.reg .rsi == some (.ptr 0 704) && w769.S1.reg .rsp == some (.ptr 0 32) &&
    w769.S1.reg .r12 == some (.lit 0) && w769.S1.reg .r13 == some (.lit 0) &&
    w769.S1.reg .r14 == some (.lit 576460752303423360) && loadSym w769.S1.mem 0 128 8 == .lit 576460752303423360 &&
    loadSym w769.S1.mem 0 48 8 == .lit 8 && writesWithin w769.S1 [(0, 48, 56), (0, 128, 136)] &&
    w769.S1.regions == [2400]) = true := by
  decide +kernel

theorem w779_ok : (csOk w779.S0 && keeps w779.S0 [.rdx, .rdi, .r8, .r9, .r10, .r11] &&
    w779.S0.reg .rax == some (.ptr 0 1760) && w779.S0.reg .rcx == some (.lit 0) &&
    w779.S0.reg .rsi == some (.ptr 0 704) && w779.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w779.S0.mem 0 720 8 == .lit 0 && loadSym w779.S0.mem 0 712 8 == .lit 0 &&
    loadSym w779.S0.mem 0 704 8 == .lit 0 && loadSym w779.S0.mem 0 120 8 == .load 0 48 8 &&
    writesWithin w779.S0 [(0, 120, 128), (0, 704, 728)] && w779.S0.regions == [2400]) = true := by
  decide +kernel

end

end X86.Pilot.LeafBalanceW4
