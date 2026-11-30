module

public import X86.Spec.Kit
public import X86.Code.F.Leaf_prove_balance
public meta import X86.Code.F.Leaf_prove_balance
public meta import X86.Sym

/-!
# `prove_balance`: walks of the spare buffers' loop (911 to 911 or 952)

Cuts: the standard ones and the loop's exit (952). R13 literal per tree `t` (`160 + 24 t`), so the rows' length
and the spare buffer's header are frame words. Walks `wS t` (911: the length test, the truncation, or the call of
`__rust_alloc`), `wT t` (934, after `dispatch`: the old block's capacity test, the header, or the call of `free`),
`wU t` (938, after `free`: the header). Region 0 is the frame from `B - 32`.
-/

namespace X86.Pilot.LeafBalanceSW

open X86.Sym X86.Code.F.Leaf_prove_balance

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Tree `t`'s rows' length; the spare buffer's length it needs. -/
def lenR (t : Nat) : Sym := .load 0 (448 + 48 * t) 8
def needS (t : Nat) : Sym := .bin .and .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64 (lenR t) (.lit 1))) (.reg .r14)

/-- The start at tree `t`. -/
def SS (t : Nat) : SState := (init [2400] [(.rsp, .ptr 0 32), (.r13, .lit (160 + 24 * t))]).withAlign 0 5
sym_walk wS0 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 952, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352,
    1385, 1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 911 (SS 0)
sym_walk wS1 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 952, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352,
    1385, 1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 911 (SS 1)
sym_walk wS2 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 952, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352,
    1385, 1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 911 (SS 2)
sym_walk wT0 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 952, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352,
    1385, 1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 934 (SS 0)
sym_walk wT1 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 952, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352,
    1385, 1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 934 (SS 1)
sym_walk wT2 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 952, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352,
    1385, 1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 934 (SS 2)
sym_walk wU0 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 952, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352,
    1385, 1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 938 (SS 0)
sym_walk wU1 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 952, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352,
    1385, 1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 938 (SS 1)
sym_walk wU2 := run code jumps [10, 140, 153, 172, 231, 239, 310, 387, 437, 460, 518, 640, 653, 665, 701, 779, 787,
    806, 872, 911, 952, 987, 1015, 1023, 1044, 1108, 1119, 1151, 1157, 1191, 1197, 1226, 1293, 1309, 1339, 1352,
    1385, 1410, 1416, 1441, 1451, 1453, 1476, 1488, 1695] 938 (SS 2)

theorem wS0_ok : (
    keeps wS0.S0 [.rbp, .r14, .r15] && wS0.S0.reg .rsp == some (.ptr 0 32) &&
    wS0.S0.reg .rbx == some (.bin .shr .W64 (needS 0) (.lit 6)) &&
    wS0.S0.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (needS 0) (.lit 6)) (.reg .r12)) &&
    wS0.S0.reg .r13 == some (.lit 184) && wS0.S0.regions == [2400] && writesWithin wS0.S0 [] &&
    keeps wS0.S1 [.rbp, .r14, .r15] && wS0.S1.reg .rsp == some (.ptr 0 32) &&
    wS0.S1.reg .rbx == some (.bin .shr .W64 (needS 0) (.lit 6)) &&
    wS0.S1.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (needS 0) (.lit 6)) (.reg .r12)) &&
    wS0.S1.reg .r13 == some (.lit 184) && wS0.S1.regions == [2400] && loadSym wS0.S1.mem 0 592 8 == needS 0 &&
    writesWithin wS0.S1 [(0, 592, 600)] && keeps wS0.S2 [.rbp, .r12, .r14, .r15] &&
    wS0.S2.reg .r13 == some (.lit 160) && wS0.S2.reg .rbx == some (needS 0) &&
    wS0.S2.reg .rdi == some (.bin .shl .W64 (needS 0) (.lit 4)) && wS0.S2.reg .rsi == some (.lit 8) &&
    wS0.S2.reg .rsp == some (.ptr 0 24) && loadSym wS0.S2.mem 0 24 8 == .retAddr &&
    writesWithin wS0.S2 [(0, 24, 32), (0, 192, 208)] && wS0.S2.regions == [2400]) = true := by
  decide +kernel

theorem wT0_ok : (
    keeps wT0.S0 [.rbp, .r14, .r15] && wT0.S0.reg .rsp == some (.ptr 0 32) &&
    wT0.S0.reg .rbx == some (.bin .shr .W64 (.reg .rbx) (.lit 6)) &&
    wT0.S0.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (.reg .rbx) (.lit 6)) (.reg .r12)) &&
    wT0.S0.reg .r13 == some (.lit 184) && wT0.S0.regions == [2400] &&
    loadSym wT0.S0.mem 0 576 8 == .reg .rbx && loadSym wT0.S0.mem 0 584 8 == .reg .r15 &&
    loadSym wT0.S0.mem 0 592 8 == .reg .rbx && writesWithin wT0.S0 [(0, 576, 600)] &&
    keeps wT0.S1 [.rbx, .rbp, .r12, .r14, .r15] && wT0.S1.reg .r13 == some (.lit 160) &&
    wT0.S1.reg .rdi == some (.load 0 584 8) && wT0.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym wT0.S1.mem 0 24 8 == .retAddr && writesWithin wT0.S1 [(0, 24, 32)] && wT0.S1.regions == [2400]) = true := by
  decide +kernel

theorem wU0_ok : (
    keeps wU0.S0 [.rbp, .r14, .r15] && wU0.S0.reg .rsp == some (.ptr 0 32) &&
    wU0.S0.reg .rbx == some (.bin .shr .W64 (.reg .rbx) (.lit 6)) &&
    wU0.S0.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (.reg .rbx) (.lit 6)) (.reg .r12)) &&
    wU0.S0.reg .r13 == some (.lit 184) && wU0.S0.regions == [2400] &&
    loadSym wU0.S0.mem 0 576 8 == .reg .rbx && loadSym wU0.S0.mem 0 584 8 == .reg .r15 &&
    loadSym wU0.S0.mem 0 592 8 == .reg .rbx && writesWithin wU0.S0 [(0, 576, 600)]) = true := by
  decide +kernel

theorem wS1_ok : (
    keeps wS1.S0 [.rbp, .r14, .r15] && wS1.S0.reg .rsp == some (.ptr 0 32) &&
    wS1.S0.reg .rbx == some (.bin .shr .W64 (needS 1) (.lit 6)) &&
    wS1.S0.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (needS 1) (.lit 6)) (.reg .r12)) &&
    wS1.S0.reg .r13 == some (.lit 208) && wS1.S0.regions == [2400] && writesWithin wS1.S0 [] &&
    keeps wS1.S1 [.rbp, .r14, .r15] && wS1.S1.reg .rsp == some (.ptr 0 32) &&
    wS1.S1.reg .rbx == some (.bin .shr .W64 (needS 1) (.lit 6)) &&
    wS1.S1.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (needS 1) (.lit 6)) (.reg .r12)) &&
    wS1.S1.reg .r13 == some (.lit 208) && wS1.S1.regions == [2400] && loadSym wS1.S1.mem 0 616 8 == needS 1 &&
    writesWithin wS1.S1 [(0, 616, 624)] && keeps wS1.S2 [.rbp, .r12, .r14, .r15] &&
    wS1.S2.reg .r13 == some (.lit 184) && wS1.S2.reg .rbx == some (needS 1) &&
    wS1.S2.reg .rdi == some (.bin .shl .W64 (needS 1) (.lit 4)) && wS1.S2.reg .rsi == some (.lit 8) &&
    wS1.S2.reg .rsp == some (.ptr 0 24) && loadSym wS1.S2.mem 0 24 8 == .retAddr &&
    writesWithin wS1.S2 [(0, 24, 32), (0, 192, 208)] && wS1.S2.regions == [2400]) = true := by
  decide +kernel

theorem wT1_ok : (
    keeps wT1.S0 [.rbp, .r14, .r15] && wT1.S0.reg .rsp == some (.ptr 0 32) &&
    wT1.S0.reg .rbx == some (.bin .shr .W64 (.reg .rbx) (.lit 6)) &&
    wT1.S0.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (.reg .rbx) (.lit 6)) (.reg .r12)) &&
    wT1.S0.reg .r13 == some (.lit 208) && wT1.S0.regions == [2400] &&
    loadSym wT1.S0.mem 0 600 8 == .reg .rbx && loadSym wT1.S0.mem 0 608 8 == .reg .r15 &&
    loadSym wT1.S0.mem 0 616 8 == .reg .rbx && writesWithin wT1.S0 [(0, 600, 624)] &&
    keeps wT1.S1 [.rbx, .rbp, .r12, .r14, .r15] && wT1.S1.reg .r13 == some (.lit 184) &&
    wT1.S1.reg .rdi == some (.load 0 608 8) && wT1.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym wT1.S1.mem 0 24 8 == .retAddr && writesWithin wT1.S1 [(0, 24, 32)] && wT1.S1.regions == [2400]) = true := by
  decide +kernel

theorem wU1_ok : (
    keeps wU1.S0 [.rbp, .r14, .r15] && wU1.S0.reg .rsp == some (.ptr 0 32) &&
    wU1.S0.reg .rbx == some (.bin .shr .W64 (.reg .rbx) (.lit 6)) &&
    wU1.S0.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (.reg .rbx) (.lit 6)) (.reg .r12)) &&
    wU1.S0.reg .r13 == some (.lit 208) && wU1.S0.regions == [2400] &&
    loadSym wU1.S0.mem 0 600 8 == .reg .rbx && loadSym wU1.S0.mem 0 608 8 == .reg .r15 &&
    loadSym wU1.S0.mem 0 616 8 == .reg .rbx && writesWithin wU1.S0 [(0, 600, 624)]) = true := by
  decide +kernel

theorem wS2_ok : (
    keeps wS2.S0 [.rbp, .r14, .r15] && wS2.S0.reg .rsp == some (.ptr 0 32) &&
    wS2.S0.reg .rbx == some (.bin .shr .W64 (needS 2) (.lit 6)) &&
    wS2.S0.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (needS 2) (.lit 6)) (.reg .r12)) &&
    wS2.S0.reg .r13 == some (.lit 232) && wS2.S0.regions == [2400] && writesWithin wS2.S0 [] &&
    keeps wS2.S1 [.rbp, .r14, .r15] && wS2.S1.reg .rsp == some (.ptr 0 32) &&
    wS2.S1.reg .rbx == some (.bin .shr .W64 (needS 2) (.lit 6)) &&
    wS2.S1.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (needS 2) (.lit 6)) (.reg .r12)) &&
    wS2.S1.reg .r13 == some (.lit 232) && wS2.S1.regions == [2400] && loadSym wS2.S1.mem 0 640 8 == needS 2 &&
    writesWithin wS2.S1 [(0, 640, 648)] && keeps wS2.S2 [.rbp, .r12, .r14, .r15] &&
    wS2.S2.reg .r13 == some (.lit 208) && wS2.S2.reg .rbx == some (needS 2) &&
    wS2.S2.reg .rdi == some (.bin .shl .W64 (needS 2) (.lit 4)) && wS2.S2.reg .rsi == some (.lit 8) &&
    wS2.S2.reg .rsp == some (.ptr 0 24) && loadSym wS2.S2.mem 0 24 8 == .retAddr &&
    writesWithin wS2.S2 [(0, 24, 32), (0, 192, 208)] && wS2.S2.regions == [2400]) = true := by
  decide +kernel

theorem wT2_ok : (
    keeps wT2.S0 [.rbp, .r14, .r15] && wT2.S0.reg .rsp == some (.ptr 0 32) &&
    wT2.S0.reg .rbx == some (.bin .shr .W64 (.reg .rbx) (.lit 6)) &&
    wT2.S0.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (.reg .rbx) (.lit 6)) (.reg .r12)) &&
    wT2.S0.reg .r13 == some (.lit 232) && wT2.S0.regions == [2400] &&
    loadSym wT2.S0.mem 0 624 8 == .reg .rbx && loadSym wT2.S0.mem 0 632 8 == .reg .r15 &&
    loadSym wT2.S0.mem 0 640 8 == .reg .rbx && writesWithin wT2.S0 [(0, 624, 648)] &&
    keeps wT2.S1 [.rbx, .rbp, .r12, .r14, .r15] && wT2.S1.reg .r13 == some (.lit 208) &&
    wT2.S1.reg .rdi == some (.load 0 632 8) && wT2.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym wT2.S1.mem 0 24 8 == .retAddr && writesWithin wT2.S1 [(0, 24, 32)] && wT2.S1.regions == [2400]) = true := by
  decide +kernel

theorem wU2_ok : (
    keeps wU2.S0 [.rbp, .r14, .r15] && wU2.S0.reg .rsp == some (.ptr 0 32) &&
    wU2.S0.reg .rbx == some (.bin .shr .W64 (.reg .rbx) (.lit 6)) &&
    wU2.S0.reg .r12 == some (.bin .add .W64 (.bin .shr .W64 (.reg .rbx) (.lit 6)) (.reg .r12)) &&
    wU2.S0.reg .r13 == some (.lit 232) && wU2.S0.regions == [2400] &&
    loadSym wU2.S0.mem 0 624 8 == .reg .rbx && loadSym wU2.S0.mem 0 632 8 == .reg .r15 &&
    loadSym wU2.S0.mem 0 640 8 == .reg .rbx && writesWithin wU2.S0 [(0, 624, 648)]) = true := by
  decide +kernel

end

end X86.Pilot.LeafBalanceSW
