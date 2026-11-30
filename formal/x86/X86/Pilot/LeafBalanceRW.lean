module

public import X86.Spec.Kit
public import X86.Code.F.Leaf_prove_balance
public meta import X86.Code.F.Leaf_prove_balance
public meta import X86.Sym

/-!
# `prove_balance`: walks of a tree's root (665 to 779)

Cuts: the standard ones and the product loop's end (718, `.L…_84`) and the root's store (745, `.L…_88`). Walks
`wA t` (665, the pop: RBX the frame's reference to tree `t`'s levels, R13 `t`; the levels' header is region 0 at
`1760 + 24 t` through the reference's word, the top region 1), `wB` (689, after the runs' `free`), `wC` (708, after a
product), `wD t` (718, the push: R14's top region 1), `wE` (727, after the values' `free`), `wF t` (745, the store).
Region 0 is the frame from `B - 32`.
-/

namespace X86.Pilot.LeafBalanceRW

open X86.Sym X86.Code.F.Leaf_prove_balance

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Tree `t`'s levels' length, pointer; the top's offset; its address, both orders. -/
def lenS (t : Nat) : Sym := .load 0 (1776 + 24 * t) 8
def offS (t : Nat) : Sym := .bin .shl .W64 (.bin .add .W64 (.bin .add .W64 (lenS t) (.lit 18446744073709551615))
  (.bin .mul .W64 (.bin .add .W64 (lenS t) (.lit 18446744073709551615)) (.lit 2))) (.lit 4)
def elA (t : Nat) : Sym := .bin .add .W64 (.load 0 (1768 + 24 * t) 8) (offS t)
def elB (t : Nat) : Sym := .bin .add .W64 (offS t) (.load 0 (1768 + 24 * t) 8)

/-- The pop's start. -/
def SA (t : Nat) : SState :=
  ((((init [2400, 48] [(.rsp, .ptr 0 32), (.rbx, .ptr 0 ((432 + 8 * t : Nat) : Int)), (.r13, .lit t)]).withAlign
    0 5).withAlias (.load 0 (432 + 8 * t) 8) 0 ((1760 + 24 * t : Nat) : Int)).withAlias (elA t) 1 0).withAlias
    (elB t) 1 0
/-- The frame alone. -/
def SB : SState := (init [2400] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- The push's start: R14's top, the levels' header through frame 56. -/
def SD (t : Nat) : SState := (((init [2400, 48] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r14) 1 0).withAlias
  (.load 0 88 8) 0 ((1760 + 24 * t : Nat) : Int)
/-- The store's start. -/
def SF (t : Nat) : SState :=
  (init [2400] [(.rsp, .ptr 0 32), (.rbx, .ptr 0 ((432 + 8 * t : Nat) : Int)), (.r13, .lit t)]).withAlign 0 5
sym_walk wA0 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 718, 745, 779,
    787, 806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352,
    1385, 1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 665 (SA 0)
sym_walk wA1 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 718, 745, 779,
    787, 806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352,
    1385, 1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 665 (SA 1)
sym_walk wA2 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 718, 745, 779,
    787, 806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352,
    1385, 1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 665 (SA 2)
sym_walk wB := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 718, 745, 779,
    787, 806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352,
    1385, 1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 689 SB
sym_walk wC := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 718, 745, 779,
    787, 806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352,
    1385, 1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 708 SB
sym_walk wD0 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 718, 745, 779,
    787, 806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352,
    1385, 1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 718 (SD 0)
sym_walk wD1 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 718, 745, 779,
    787, 806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352,
    1385, 1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 718 (SD 1)
sym_walk wD2 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 718, 745, 779,
    787, 806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352,
    1385, 1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 718 (SD 2)
sym_walk wE := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 718, 745, 779,
    787, 806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352,
    1385, 1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 727 SB
sym_walk wF0 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 718, 745, 779,
    787, 806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352,
    1385, 1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 745 (SF 0)
sym_walk wF1 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 718, 745, 779,
    787, 806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352,
    1385, 1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 745 (SF 1)
sym_walk wF2 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 718, 745, 779,
    787, 806, 872, 911, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352,
    1385, 1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 745 (SF 2)

theorem wA0_ok : (
    keeps wA0.S2 [.rbp] && wA0.S2.reg .rsp == some (.ptr 0 32) && wA0.S2.reg .r15 == some (.lit 1) &&
    wA0.S2.reg .r12 == some (.lit 0) && wA0.S2.reg .r14 == some (elB 0) &&
    loadSym wA0.S2.mem 0 40 8 == .ptr 0 432 && loadSym wA0.S2.mem 0 48 8 == .load 1 0 8 &&
    loadSym wA0.S2.mem 0 56 8 == .load 1 16 8 && loadSym wA0.S2.mem 0 64 8 == .load 1 8 8 &&
    loadSym wA0.S2.mem 0 72 8 == lenS 0 && loadSym wA0.S2.mem 0 88 8 == .load 0 432 8 &&
    loadSym wA0.S2.mem 0 144 8 == .lit 0 &&
    loadSym wA0.S2.mem 0 1776 8 == .bin .add .W64 (lenS 0) (.lit 18446744073709551615) &&
    writesWithin wA0.S2 [(0, 40, 80), (0, 88, 96), (0, 144, 152), (0, 1776, 1784)] &&
    wA0.S2.regions == [2400, 48] && keeps wA0.S3 [.rbp] && wA0.S3.reg .rsp == some (.ptr 0 32) &&
    wA0.S3.reg .r15 == some (.lit 1) && wA0.S3.reg .r12 == some (.lit 0) &&
    wA0.S3.reg .r14 == some (elB 0) && loadSym wA0.S3.mem 0 40 8 == .ptr 0 432 &&
    loadSym wA0.S3.mem 0 48 8 == .load 1 0 8 && loadSym wA0.S3.mem 0 56 8 == .load 1 16 8 &&
    loadSym wA0.S3.mem 0 64 8 == .load 1 8 8 && loadSym wA0.S3.mem 0 72 8 == lenS 0 &&
    loadSym wA0.S3.mem 0 88 8 == .load 0 432 8 && loadSym wA0.S3.mem 0 144 8 == .lit 0 &&
    loadSym wA0.S3.mem 0 1776 8 == .bin .add .W64 (lenS 0) (.lit 18446744073709551615) &&
    writesWithin wA0.S3 [(0, 40, 80), (0, 88, 96), (0, 144, 152), (0, 1776, 1784)] &&
    wA0.S3.regions == [2400, 48] && wA0.S3.reg .rbx == some (.bin .add .W64 (.load 1 8 8) (.lit 8)) &&
    wA0.S3.reg .r13 == some (.load 1 16 8) && keeps wA0.S4 [.rbp] &&
    wA0.S4.reg .rsp == some (.ptr 0 24) && wA0.S4.reg .rdi == some (.load 1 32 8) &&
    wA0.S4.reg .rbx == some (.ptr 0 432) && wA0.S4.reg .r13 == some (.lit 0) &&
    wA0.S4.reg .r15 == some (.load 1 0 8) && wA0.S4.reg .r12 == some (.load 1 8 8) &&
    wA0.S4.reg .r14 == some (elB 0) && loadSym wA0.S4.mem 0 24 8 == .retAddr &&
    loadSym wA0.S4.mem 0 56 8 == .load 1 16 8 && loadSym wA0.S4.mem 0 72 8 == lenS 0 &&
    loadSym wA0.S4.mem 0 88 8 == .load 0 432 8 &&
    loadSym wA0.S4.mem 0 1776 8 == .bin .add .W64 (lenS 0) (.lit 18446744073709551615) &&
    writesWithin wA0.S4 [(0, 24, 32), (0, 56, 64), (0, 72, 80), (0, 88, 96), (0, 1776, 1784)] &&
    wA0.S4.regions == [2400, 48]) = true := by
  decide +kernel

theorem wA1_ok : (
    keeps wA1.S2 [.rbp] && wA1.S2.reg .rsp == some (.ptr 0 32) && wA1.S2.reg .r15 == some (.lit 1) &&
    wA1.S2.reg .r12 == some (.lit 0) && wA1.S2.reg .r14 == some (elB 1) &&
    loadSym wA1.S2.mem 0 40 8 == .ptr 0 440 && loadSym wA1.S2.mem 0 48 8 == .load 1 0 8 &&
    loadSym wA1.S2.mem 0 56 8 == .load 1 16 8 && loadSym wA1.S2.mem 0 64 8 == .load 1 8 8 &&
    loadSym wA1.S2.mem 0 72 8 == lenS 1 && loadSym wA1.S2.mem 0 88 8 == .load 0 440 8 &&
    loadSym wA1.S2.mem 0 144 8 == .lit 1 &&
    loadSym wA1.S2.mem 0 1800 8 == .bin .add .W64 (lenS 1) (.lit 18446744073709551615) &&
    writesWithin wA1.S2 [(0, 40, 80), (0, 88, 96), (0, 144, 152), (0, 1800, 1808)] &&
    wA1.S2.regions == [2400, 48] && keeps wA1.S3 [.rbp] && wA1.S3.reg .rsp == some (.ptr 0 32) &&
    wA1.S3.reg .r15 == some (.lit 1) && wA1.S3.reg .r12 == some (.lit 0) &&
    wA1.S3.reg .r14 == some (elB 1) && loadSym wA1.S3.mem 0 40 8 == .ptr 0 440 &&
    loadSym wA1.S3.mem 0 48 8 == .load 1 0 8 && loadSym wA1.S3.mem 0 56 8 == .load 1 16 8 &&
    loadSym wA1.S3.mem 0 64 8 == .load 1 8 8 && loadSym wA1.S3.mem 0 72 8 == lenS 1 &&
    loadSym wA1.S3.mem 0 88 8 == .load 0 440 8 && loadSym wA1.S3.mem 0 144 8 == .lit 1 &&
    loadSym wA1.S3.mem 0 1800 8 == .bin .add .W64 (lenS 1) (.lit 18446744073709551615) &&
    writesWithin wA1.S3 [(0, 40, 80), (0, 88, 96), (0, 144, 152), (0, 1800, 1808)] &&
    wA1.S3.regions == [2400, 48] && wA1.S3.reg .rbx == some (.bin .add .W64 (.load 1 8 8) (.lit 8)) &&
    wA1.S3.reg .r13 == some (.load 1 16 8) && keeps wA1.S4 [.rbp] &&
    wA1.S4.reg .rsp == some (.ptr 0 24) && wA1.S4.reg .rdi == some (.load 1 32 8) &&
    wA1.S4.reg .rbx == some (.ptr 0 440) && wA1.S4.reg .r13 == some (.lit 1) &&
    wA1.S4.reg .r15 == some (.load 1 0 8) && wA1.S4.reg .r12 == some (.load 1 8 8) &&
    wA1.S4.reg .r14 == some (elB 1) && loadSym wA1.S4.mem 0 24 8 == .retAddr &&
    loadSym wA1.S4.mem 0 56 8 == .load 1 16 8 && loadSym wA1.S4.mem 0 72 8 == lenS 1 &&
    loadSym wA1.S4.mem 0 88 8 == .load 0 440 8 &&
    loadSym wA1.S4.mem 0 1800 8 == .bin .add .W64 (lenS 1) (.lit 18446744073709551615) &&
    writesWithin wA1.S4 [(0, 24, 32), (0, 56, 64), (0, 72, 80), (0, 88, 96), (0, 1800, 1808)] &&
    wA1.S4.regions == [2400, 48]) = true := by
  decide +kernel

theorem wA2_ok : (
    keeps wA2.S2 [.rbp] && wA2.S2.reg .rsp == some (.ptr 0 32) && wA2.S2.reg .r15 == some (.lit 1) &&
    wA2.S2.reg .r12 == some (.lit 0) && wA2.S2.reg .r14 == some (elB 2) &&
    loadSym wA2.S2.mem 0 40 8 == .ptr 0 448 && loadSym wA2.S2.mem 0 48 8 == .load 1 0 8 &&
    loadSym wA2.S2.mem 0 56 8 == .load 1 16 8 && loadSym wA2.S2.mem 0 64 8 == .load 1 8 8 &&
    loadSym wA2.S2.mem 0 72 8 == lenS 2 && loadSym wA2.S2.mem 0 88 8 == .load 0 448 8 &&
    loadSym wA2.S2.mem 0 144 8 == .lit 2 &&
    loadSym wA2.S2.mem 0 1824 8 == .bin .add .W64 (lenS 2) (.lit 18446744073709551615) &&
    writesWithin wA2.S2 [(0, 40, 80), (0, 88, 96), (0, 144, 152), (0, 1824, 1832)] &&
    wA2.S2.regions == [2400, 48] && keeps wA2.S3 [.rbp] && wA2.S3.reg .rsp == some (.ptr 0 32) &&
    wA2.S3.reg .r15 == some (.lit 1) && wA2.S3.reg .r12 == some (.lit 0) &&
    wA2.S3.reg .r14 == some (elB 2) && loadSym wA2.S3.mem 0 40 8 == .ptr 0 448 &&
    loadSym wA2.S3.mem 0 48 8 == .load 1 0 8 && loadSym wA2.S3.mem 0 56 8 == .load 1 16 8 &&
    loadSym wA2.S3.mem 0 64 8 == .load 1 8 8 && loadSym wA2.S3.mem 0 72 8 == lenS 2 &&
    loadSym wA2.S3.mem 0 88 8 == .load 0 448 8 && loadSym wA2.S3.mem 0 144 8 == .lit 2 &&
    loadSym wA2.S3.mem 0 1824 8 == .bin .add .W64 (lenS 2) (.lit 18446744073709551615) &&
    writesWithin wA2.S3 [(0, 40, 80), (0, 88, 96), (0, 144, 152), (0, 1824, 1832)] &&
    wA2.S3.regions == [2400, 48] && wA2.S3.reg .rbx == some (.bin .add .W64 (.load 1 8 8) (.lit 8)) &&
    wA2.S3.reg .r13 == some (.load 1 16 8) && keeps wA2.S4 [.rbp] &&
    wA2.S4.reg .rsp == some (.ptr 0 24) && wA2.S4.reg .rdi == some (.load 1 32 8) &&
    wA2.S4.reg .rbx == some (.ptr 0 448) && wA2.S4.reg .r13 == some (.lit 2) &&
    wA2.S4.reg .r15 == some (.load 1 0 8) && wA2.S4.reg .r12 == some (.load 1 8 8) &&
    wA2.S4.reg .r14 == some (elB 2) && loadSym wA2.S4.mem 0 24 8 == .retAddr &&
    loadSym wA2.S4.mem 0 56 8 == .load 1 16 8 && loadSym wA2.S4.mem 0 72 8 == lenS 2 &&
    loadSym wA2.S4.mem 0 88 8 == .load 0 448 8 &&
    loadSym wA2.S4.mem 0 1824 8 == .bin .add .W64 (lenS 2) (.lit 18446744073709551615) &&
    writesWithin wA2.S4 [(0, 24, 32), (0, 56, 64), (0, 72, 80), (0, 88, 96), (0, 1824, 1832)] &&
    wA2.S4.regions == [2400, 48]) = true := by
  decide +kernel

theorem wB_ok : (
    keeps wB.S0 [.rbp, .r14] && wB.S0.reg .rsp == some (.ptr 0 32) &&
    wB.S0.reg .r15 == some (.lit 1) && wB.S0.reg .r12 == some (.lit 0) &&
    loadSym wB.S0.mem 0 40 8 == .reg .rbx && loadSym wB.S0.mem 0 48 8 == .reg .r15 &&
    loadSym wB.S0.mem 0 64 8 == .reg .r12 && loadSym wB.S0.mem 0 144 8 == .reg .r13 &&
    writesWithin wB.S0 [(0, 40, 56), (0, 64, 72), (0, 144, 152)] && wB.S0.regions == [2400] &&
    keeps wB.S1 [.rbp, .r14] && wB.S1.reg .rsp == some (.ptr 0 32) &&
    wB.S1.reg .r15 == some (.lit 1) && wB.S1.reg .r12 == some (.lit 0) &&
    loadSym wB.S1.mem 0 40 8 == .reg .rbx && loadSym wB.S1.mem 0 48 8 == .reg .r15 &&
    loadSym wB.S1.mem 0 64 8 == .reg .r12 && loadSym wB.S1.mem 0 144 8 == .reg .r13 &&
    writesWithin wB.S1 [(0, 40, 56), (0, 64, 72), (0, 144, 152)] && wB.S1.regions == [2400] &&
    wB.S1.reg .rbx == some (.bin .add .W64 (.reg .r12) (.lit 8)) &&
    wB.S1.reg .r13 == some (.load 0 56 8)) = true := by
  decide +kernel

theorem wC_ok : (
    keeps wC.S0 [.rbp, .r14] && wC.S0.reg .rsp == some (.ptr 0 32) &&
    wC.S0.reg .rbx == some (.bin .add .W64 (.lit 16) (.reg .rbx)) &&
    wC.S0.reg .r12 == some (.reg .rdx) &&
    wC.S0.reg .r13 == some (.bin .sub .W64 (.reg .r13) (.lit 1)) &&
    wC.S0.reg .r15 == some (.reg .rax) && writesWithin wC.S0 [] && wC.S0.regions == [2400]) = true := by
  decide +kernel

theorem wD0_ok : (
    keeps wD0.S0 [.rbp, .r12, .r15] && wD0.S0.reg .rsp == some (.ptr 0 32) &&
    wD0.S0.reg .rbx == some (.load 0 40 8) && wD0.S0.reg .r13 == some (.load 0 144 8) &&
    loadSym wD0.S0.mem 0 1776 8 == .load 0 72 8 && loadSym wD0.S0.mem 1 0 8 == .load 0 48 8 &&
    loadSym wD0.S0.mem 1 8 8 == .load 0 64 8 && loadSym wD0.S0.mem 1 16 8 == .load 0 56 8 &&
    loadSym wD0.S0.mem 1 24 8 == .lit 0 && loadSym wD0.S0.mem 1 32 8 == .lit 8 &&
    loadSym wD0.S0.mem 1 40 8 == .lit 0 && writesWithin wD0.S0 [(0, 1776, 1784), (1, 0, 48)] &&
    wD0.S0.regions == [2400, 48] && keeps wD0.S1 [.rbp, .r12, .r15] &&
    wD0.S1.reg .rsp == some (.ptr 0 32) && wD0.S1.reg .rbx == some (.load 0 40 8) &&
    wD0.S1.reg .r13 == some (.load 0 144 8) && writesWithin wD0.S1 [] &&
    wD0.S1.regions == [2400, 48] && keeps wD0.S2 [.rbp, .r12, .r15] &&
    wD0.S2.reg .rsp == some (.ptr 0 24) && wD0.S2.reg .rbx == some (.load 0 40 8) &&
    wD0.S2.reg .r13 == some (.load 0 144 8) && wD0.S2.reg .rdi == some (.load 0 64 8) &&
    loadSym wD0.S2.mem 0 24 8 == .retAddr && writesWithin wD0.S2 [(0, 24, 32)] &&
    wD0.S2.regions == [2400, 48]) = true := by
  decide +kernel

theorem wD1_ok : (
    keeps wD1.S0 [.rbp, .r12, .r15] && wD1.S0.reg .rsp == some (.ptr 0 32) &&
    wD1.S0.reg .rbx == some (.load 0 40 8) && wD1.S0.reg .r13 == some (.load 0 144 8) &&
    loadSym wD1.S0.mem 0 1800 8 == .load 0 72 8 && loadSym wD1.S0.mem 1 0 8 == .load 0 48 8 &&
    loadSym wD1.S0.mem 1 8 8 == .load 0 64 8 && loadSym wD1.S0.mem 1 16 8 == .load 0 56 8 &&
    loadSym wD1.S0.mem 1 24 8 == .lit 0 && loadSym wD1.S0.mem 1 32 8 == .lit 8 &&
    loadSym wD1.S0.mem 1 40 8 == .lit 0 && writesWithin wD1.S0 [(0, 1800, 1808), (1, 0, 48)] &&
    wD1.S0.regions == [2400, 48] && keeps wD1.S1 [.rbp, .r12, .r15] &&
    wD1.S1.reg .rsp == some (.ptr 0 32) && wD1.S1.reg .rbx == some (.load 0 40 8) &&
    wD1.S1.reg .r13 == some (.load 0 144 8) && writesWithin wD1.S1 [] &&
    wD1.S1.regions == [2400, 48] && keeps wD1.S2 [.rbp, .r12, .r15] &&
    wD1.S2.reg .rsp == some (.ptr 0 24) && wD1.S2.reg .rbx == some (.load 0 40 8) &&
    wD1.S2.reg .r13 == some (.load 0 144 8) && wD1.S2.reg .rdi == some (.load 0 64 8) &&
    loadSym wD1.S2.mem 0 24 8 == .retAddr && writesWithin wD1.S2 [(0, 24, 32)] &&
    wD1.S2.regions == [2400, 48]) = true := by
  decide +kernel

theorem wD2_ok : (
    keeps wD2.S0 [.rbp, .r12, .r15] && wD2.S0.reg .rsp == some (.ptr 0 32) &&
    wD2.S0.reg .rbx == some (.load 0 40 8) && wD2.S0.reg .r13 == some (.load 0 144 8) &&
    loadSym wD2.S0.mem 0 1824 8 == .load 0 72 8 && loadSym wD2.S0.mem 1 0 8 == .load 0 48 8 &&
    loadSym wD2.S0.mem 1 8 8 == .load 0 64 8 && loadSym wD2.S0.mem 1 16 8 == .load 0 56 8 &&
    loadSym wD2.S0.mem 1 24 8 == .lit 0 && loadSym wD2.S0.mem 1 32 8 == .lit 8 &&
    loadSym wD2.S0.mem 1 40 8 == .lit 0 && writesWithin wD2.S0 [(0, 1824, 1832), (1, 0, 48)] &&
    wD2.S0.regions == [2400, 48] && keeps wD2.S1 [.rbp, .r12, .r15] &&
    wD2.S1.reg .rsp == some (.ptr 0 32) && wD2.S1.reg .rbx == some (.load 0 40 8) &&
    wD2.S1.reg .r13 == some (.load 0 144 8) && writesWithin wD2.S1 [] &&
    wD2.S1.regions == [2400, 48] && keeps wD2.S2 [.rbp, .r12, .r15] &&
    wD2.S2.reg .rsp == some (.ptr 0 24) && wD2.S2.reg .rbx == some (.load 0 40 8) &&
    wD2.S2.reg .r13 == some (.load 0 144 8) && wD2.S2.reg .rdi == some (.load 0 64 8) &&
    loadSym wD2.S2.mem 0 24 8 == .retAddr && writesWithin wD2.S2 [(0, 24, 32)] &&
    wD2.S2.regions == [2400, 48]) = true := by
  decide +kernel

theorem wE_ok : (
    keeps wE.S0 [.rbx, .rbp, .r12, .r13, .r15] && wE.S0.reg .rsp == some (.ptr 0 32) &&
    writesWithin wE.S0 [] && wE.S0.regions == [2400]) = true := by
  decide +kernel

theorem wF0_ok : (
    keeps wF0.S0 [.rbp] && wF0.S0.reg .rsp == some (.ptr 0 32) &&
    wF0.S0.reg .rbx == some (.ptr 0 440) && wF0.S0.reg .r13 == some (.lit 1) &&
    loadSym wF0.S0.mem 0 704 8 == .reg .r15 && loadSym wF0.S0.mem 0 712 8 == .reg .r12 &&
    writesWithin wF0.S0 [(0, 704, 720)] && wF0.S0.regions == [2400]) = true := by
  decide +kernel

theorem wF1_ok : (
    keeps wF1.S0 [.rbp] && wF1.S0.reg .rsp == some (.ptr 0 32) &&
    wF1.S0.reg .rbx == some (.ptr 0 448) && wF1.S0.reg .r13 == some (.lit 2) &&
    loadSym wF1.S0.mem 0 720 8 == .reg .r15 && loadSym wF1.S0.mem 0 728 8 == .reg .r12 &&
    writesWithin wF1.S0 [(0, 720, 736)] && wF1.S0.regions == [2400]) = true := by
  decide +kernel

theorem wF2_ok : (
    keeps wF2.S2 [.rbp] && wF2.S2.reg .rsp == some (.ptr 0 24) &&
    wF2.S2.reg .rbx == some (.reg .r15) && wF2.S2.reg .r14 == some (.reg .r12) &&
    wF2.S2.reg .rsi == some (.load 0 704 8) && wF2.S2.reg .rdx == some (.load 0 712 8) &&
    wF2.S2.reg .rdi == some (.load 0 80 8) && wF2.S2.reg .r15 == some (.load 0 80 8) &&
    loadSym wF2.S2.mem 0 24 8 == .retAddr && loadSym wF2.S2.mem 0 736 8 == .reg .r15 &&
    loadSym wF2.S2.mem 0 744 8 == .reg .r12 && writesWithin wF2.S2 [(0, 24, 32), (0, 736, 752)] &&
    wF2.S2.regions == [2400]) = true := by
  decide +kernel

end

end X86.Pilot.LeafBalanceRW
